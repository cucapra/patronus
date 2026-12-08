// Copyright 2025-2026 Cornell University
// released under BSD 3-Clause License
// author: Zihan Li <zl2225@cornell.edu>
// author: Willow Ge <lg634@cornell.edu>

use super::JITResult;
use super::bv_codegen;
use super::slot_new::*;
use super::wide_codegen::CLBitV;
use baa::BitVecOps;

use patronus::expr::{self, TypeCheck};

use cranelift::{codegen::ir, prelude::*};
// a function that evaluates a certain set of expressions
// the pointer argument points to a u64 array containing the state data for the design under simulation.
// this is usually given by StateBuf.as_mut_slice()
pub(super) struct EvalFun(extern "C" fn(*mut u64));

impl EvalFun {
    /// # Safety
    /// caller should guarantee the memory allocated for compiled code has not been reclaimed
    pub(super) unsafe fn call(&self, state_ptr: &mut [u64]) {
        // println!("calling {:?} with {:?}", self.0, state_ptr.as_mut_ptr());
        (self.0)(state_ptr.as_mut_ptr())
    }
}
// procedure for accessing a unary arg given a CLBitV
macro_rules! uny {
    ($bitv: expr) => {
        std::convert::TryInto::<Value>::try_into((&$bitv)).unwrap()
    };
}

pub mod module_helpers {

    use crate::jit::wide_codegen::CLBitV;
    use crate::jit::{CodeGenContext, expr_graph::BottomUpExprGraph, slot_new::StateBuf};

    use super::JITResult;
    use cranelift::{
        jit::{JITBuilder, JITModule},
        module::Module,
        prelude::*,
    };
    use patronus::expr::{self, ForEachChild, TypeCheck};
    use patronus::system::*;
    use rustc_hash::FxHashMap;

    use super::EvalFun;

    pub fn new_m(flags: Option<&str>) -> JITModule {
        let mut default_flags = FxHashMap::from_iter([("regalloc_algorithm", "single_pass")]);
        default_flags.extend(
            flags
                .map(|s| {
                    s.split(",").map(|flag| {
                        flag.split_once(":")
                            .expect("flag should be a `:` separated pair")
                    })
                })
                .into_iter()
                .flatten(),
        );
        let builder = JITBuilder::with_flags(
            &Vec::from_iter(default_flags),
            cranelift::module::default_libcall_names(),
        )
        .unwrap_or_else(|err| panic!("fail to launch jit instance, due to: {err:?}"));

        JITModule::new(builder)
    }

    pub fn compile_transition_sys(
        m: &mut JITModule,
        expr_ctx: &expr::Context,
        sys: &TransitionSystem,
        input_state_buffer: &StateBuf,
        output_state_buffer: &StateBuf,
    ) -> JITResult<EvalFun> {
        let (next_expr_batch, states_expr): (Vec<_>, Vec<_>) = sys
            .states
            .iter()
            .filter_map(|state| state.next.map(|next| (next, state.symbol)))
            .unzip();
        let slot_offset = output_state_buffer.batch_offsets(&states_expr);
        compile_exprs(
            m,
            expr_ctx,
            &next_expr_batch,
            input_state_buffer,
            &slot_offset,
        )
    }

    pub fn compile_expr_batch(
        m: &mut JITModule,
        expr_ctx: &expr::Context,
        expr_batch: &[expr::ExprRef],
        state: &mut StateBuf,
    ) -> JITResult<EvalFun> {
        let slot_offset = state.batch_offsets(expr_batch);
        compile_exprs(m, expr_ctx, expr_batch, state, &slot_offset)
    }

    fn compile_exprs(
        m: &mut JITModule,
        expr_ctx: &expr::Context,
        expr_batch: &[expr::ExprRef],
        input_state_buffer: &StateBuf,
        out_offsets: &[usize],
    ) -> JITResult<EvalFun> {
        debug_assert_eq!(expr_batch.len(), out_offsets.len());
        let sig = Signature {
            params: vec![AbiParam::new(types::I64)],
            returns: vec![],
            call_conv: isa::CallConv::SystemV,
        };
        let mut cranelift_ctx = m.make_context();
        cranelift_ctx.func.signature = sig;

        let mut fn_builder_ctx = FunctionBuilderContext::new();
        let mut fn_builder = FunctionBuilder::new(&mut cranelift_ctx.func, &mut fn_builder_ctx);

        let entry_block = fn_builder.create_block();
        fn_builder.append_block_params_for_function_params(entry_block);
        fn_builder.switch_to_block(entry_block);
        fn_builder.seal_block(entry_block);

        let entry_params = fn_builder.block_params(entry_block);
        let in_addr = entry_params[0];
        let out_addr = entry_params[0];

        let mut codegen_ctx = CodeGenContext {
            fn_builder,
            in_addr,
            out_addr,
            input_state_buffer,
        };

        // keep track of where evaluated expressions store their results
        // TODO: while not strictly necessary, reducing allocation throughout the `Value` handling process may be desireable
        let mut evaluated: FxHashMap<expr::ExprRef, CLBitV> = FxHashMap::default();
        let bottom_up_expr_graph = BottomUpExprGraph::from_top_down_graph(expr_ctx, expr_batch);

        let mut arguments = Vec::with_capacity(4);
        let walker = bottom_up_expr_graph.walker();
        // walk graph bottom up
        for e in walker {
            // for each expression, generate code. its arguments should be in the evaluated map
            let expr = &expr_ctx[e];
            expr.for_each_child(|child| {
                arguments.push(evaluated[child].clone());
            });
            let r = codegen_ctx.expr_codegen(e, expr_ctx, &arguments);
            // println!("->{:?}", r);
            evaluated.insert(e, r);
            arguments.clear();
        }
        // now, write outputs to the output location
        for (idx, expr) in expr_batch.iter().enumerate() {
            let t = expr.get_type(expr_ctx);
            let loc = evaluated[expr].clone();
            let offset = out_offsets[idx] as u32;
            codegen_ctx.output_state(t, &loc, offset);
        }
        codegen_ctx.fn_builder.ins().return_(&[]);
        codegen_ctx.fn_builder.finalize(m.target_config());

        // println!("{}", cranelift_ctx.func);
        // println!("BEGIN FUNC\n {} \n \n", cranelift_ctx.func);

        let function_id = m.declare_anonymous_function(&cranelift_ctx.func.signature)?;
        m.define_function(function_id, &mut cranelift_ctx)?;
        m.clear_context(&mut cranelift_ctx);
        m.finalize_definitions()?;

        let fn_addr = m.get_finalized_function(function_id);

        let res = unsafe {
            // SAFETY: upheld by the unsafeness of call method
            EvalFun(std::mem::transmute::<*const u8, extern "C" fn(*mut u64)>(
                fn_addr,
            ))
        };
        // println!("finished with compilation");
        Ok(res)
    }
}

// essentially wraps the cranelift builder with some information pertinent for the BTOR use case
pub(super) struct CodeGenContext<'ctx, 'engine> {
    pub(super) fn_builder: FunctionBuilder<'ctx>,
    input_state_buffer: &'engine StateBuf,
    in_addr: Value,
    out_addr: Value,
}

macro_rules! iconst {
    ($ctx: expr, $value: expr) => {
        $ctx.fn_builder.ins().iconst(types::I64, ($value) as i64)
    };
}

impl CodeGenContext<'_, '_> {
    pub(super) fn load_input_state(
        &mut self,
        expr: expr::ExprRef,
        expr_ctx: &expr::Context,
    ) -> CLBitV {
        let param_offset = self.input_state_buffer.offset_query(expr).unwrap() as u32;
        let offset_const = iconst!(self, param_offset * types::I64.bytes());
        let slot_address = self.fn_builder.ins().iadd(self.in_addr, offset_const);

        let width = expr.get_bv_type(expr_ctx).unwrap();
        if width <= 64 {
            CLBitV::single(self.fn_builder.ins().load(
                bv_codegen::select_contain_t(width),
                // buffer is allocated by Rust, therefore trusted
                ir::MemFlagsData::trusted(),
                slot_address,
                0,
            ))
        } else {
            CLBitV::load(&mut self.fn_builder, width, slot_address)
        }
    }

    // generate code to perform the final state update for one given state
    fn output_state(&mut self, ty: expr::Type, ret_v: &CLBitV, out_offset: u32) {
        let fn_builder = &mut self.fn_builder;
        let dst_slot = fn_builder
            .ins()
            .iadd_imm_u(self.out_addr, (out_offset * types::I64.bytes()) as i64);
        let type_width = ty.get_bit_vector_width().unwrap();

        if type_width <= 64 {
            // pad if required
            let tmp = bv_codegen::extend_to_fit(
                fn_builder,
                ret_v.try_into().unwrap(),
                type_width,
                type_width,
            );
            fn_builder
                .ins()
                .store(ir::MemFlagsData::trusted(), tmp, dst_slot, 0);
        } else {
            ret_v.store(&mut self.fn_builder, type_width, dst_slot);
        }
    }

    // generate code for an expression
    // NOTE: don't personally love the 'big match' of it all, and the repetition of arg separation
    // would be nice to:
    // - share arg separation logic between expression types
    // - separate scalar-only ops for above
    pub(super) fn expr_codegen(
        &mut self,
        expr: expr::ExprRef,
        expr_ctx: &expr::Context,
        args: &[CLBitV],
    ) -> CLBitV {
        use bv_codegen::*;
        use expr::Expr;
        let b = &mut self.fn_builder;
        // println!("generating code for {:?} {:?}", expr_ctx[expr], args);

        match expr_ctx[expr] {
            Expr::BVSymbol { .. } => self.load_input_state(expr, expr_ctx),
            Expr::BVLiteral(value) => {
                let v = value.get(expr_ctx);
                if v.width() <= 64 {
                    CLBitV::single(literal(b, v, v.width()))
                } else {
                    CLBitV::lit(b, v, v.width())
                }
            }
            // unary, includes dest width
            Expr::BVNot(_, w) => {
                if w <= 64 {
                    CLBitV::single(not(b, uny!(args[0]), w))
                } else {
                    todo!()
                }
            }
            Expr::BVNegate(_, w) => {
                if w <= 64 {
                    CLBitV::single(negate(b, uny!(args[0]), w))
                } else {
                    todo!()
                }
            }
            Expr::BVAnd(..) => {
                if args[0].0.len() > 1 {
                    todo!()
                } else {
                    CLBitV::single(b.ins().band(uny!(args[0]), uny!(args[1])))
                }
            }
            Expr::BVOr(..) => {
                if args[0].0.len() > 1 {
                    todo!()
                } else {
                    CLBitV::single(b.ins().bor(uny!(args[0]), uny!(args[1])))
                }
            }

            Expr::BVXor(..) => {
                if args[0].0.len() > 1 {
                    todo!()
                } else {
                    CLBitV::single(b.ins().bxor(uny!(args[0]), uny!(args[1])))
                }
            }

            // unary, includes source and dest width
            // the 'width' field indicates destination width
            Expr::BVZeroExt { by, width, .. } => {
                let src_width = width - by;
                if src_width <= 64 {
                    if width <= 64 {
                        CLBitV::single(zero_extend(b, uny!(args[0]), by, width))
                    } else {
                        todo!()
                    }
                } else {
                    todo!()
                }
            }
            Expr::BVSignExt { by, width, .. } => {
                let src_width = width - by;
                if src_width <= 64 {
                    if width <= 64 {
                        CLBitV::single(sign_extend(b, uny!(args[0]), by, width))
                    } else {
                        todo!()
                    }
                } else {
                    todo!()
                }
            }

            Expr::BVSlice { hi, lo, e } => {
                let v = e.get_bv_type(expr_ctx).unwrap();
                if v <= 64 {
                    CLBitV::single(slice(b, uny!(args[0]), hi, lo, v))
                } else {
                    todo!()
                }
            }

            Expr::BVConcat(e1, e2, _) => {
                let w1 = e1.get_bv_type(expr_ctx).unwrap();
                let w2 = e2.get_bv_type(expr_ctx).unwrap();
                if w1 + w2 <= 64 {
                    CLBitV::single(concat(b, uny!(args[0]), w1, uny!(args[1]), w2))
                } else {
                    todo!()
                }
            }

            // binary which don't require width
            Expr::BVEqual(..) => {
                if args[0].0.len() > 1 {
                    todo!()
                } else {
                    CLBitV::single(b.ins().icmp(IntCC::Equal, uny!(args[0]), uny!(args[1])))
                }
            }

            // doesn't have overflow width, needs it
            Expr::BVImplies(e1, ..) => {
                let out_w = e1.get_bv_type(expr_ctx).unwrap();
                if out_w <= 64 {
                    CLBitV::single(implies(b, uny!(args[0]), uny!(args[1]), out_w))
                } else {
                    todo!()
                }
            }

            Expr::BVArithmeticShiftRight(.., w) => {
                if w <= 64 {
                    CLBitV::single(sra(b, uny!(args[0]), uny!(args[1]), w))
                } else {
                    todo!()
                }
            }

            Expr::BVShiftRight(.., w) => {
                if w <= 64 {
                    let arg0 = uny!(args[0]);
                    let arg1 = uny!(args[1]);
                    let opcode = match_masked_binop(&expr_ctx[expr]);

                    CLBitV::single(build_masked_binop(b, opcode, arg0, arg1, w))
                } else {
                    todo!()
                }
            }

            // binary, scalar only, output width masked
            Expr::BVShiftLeft(.., w) => {
                if w <= 64 {
                    let arg0 = uny!(args[0]);
                    let arg1 = uny!(args[1]);
                    let opcode = match_masked_binop(&expr_ctx[expr]);

                    CLBitV::single(build_masked_binop(b, opcode, arg0, arg1, w))
                } else {
                    args[0].lshift_const(b, 3)
                }
            }

            Expr::BVIte { .. } => {
                assert_eq!(args[0].0.len(), 1);
                if args[1].0.len() > 1 {
                    todo!()
                } else {
                    CLBitV::single(b.ins().select(uny!(args[0]), uny!(args[1]), uny!(args[2])))
                }
            }

            // unary only
            Expr::BVAdd(.., w) | Expr::BVSub(.., w) | Expr::BVMul(.., w) => {
                let arg0 = uny!(args[0]);
                let arg1 = uny!(args[1]);
                let opcode = match_masked_binop(&expr_ctx[expr]);

                CLBitV::single(build_masked_binop(b, opcode, arg0, arg1, w))
            }
            Expr::BVGreater(..)
            | Expr::BVGreaterEqual(..)
            | Expr::BVGreaterSigned(..)
            | Expr::BVGreaterEqualSigned(..) => {
                let cc = match_scalar_cmp(&expr_ctx[expr]);
                let out_v = b.ins().icmp(cc, uny!(args[0]), uny!(args[1]));
                CLBitV::single(out_v)
            }

            _ => panic!("unsupported op {:?}", expr_ctx[expr]),
        }
    }
}
