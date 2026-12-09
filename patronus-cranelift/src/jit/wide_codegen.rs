use baa::{BitVecOps, BitVecValueRef, WidthInt};
use cranelift::prelude::*;

#[derive(Clone)]
pub(super) struct CLBitV(pub Vec<Value>);

impl CLBitV {
    pub(crate) fn single(v: Value) -> Self {
        CLBitV(vec![v])
    }

    // TODO: these really should use constants
    //
    pub(crate) fn lit(b: &mut FunctionBuilder, value: BitVecValueRef, width: WidthInt) -> Self {
        assert_eq!(value.words().len() as u32, width.div_ceil(64));
        let outp = Vec::from_iter(
            value
                .words()
                .iter()
                .map(|wd| b.ins().iconst(types::I64, *wd as i64)),
        );
        CLBitV(outp)
    }

    pub(crate) fn load(b: &mut FunctionBuilder, width: WidthInt, base_addr: Value) -> Self {
        let num_regs = width.div_ceil(64);
        let outp = Vec::from_iter((0..num_regs).map(|oset| {
            let offset = (oset * 8) as i32;
            b.ins()
                .load(types::I64, MemFlagsData::trusted(), base_addr, offset)
        }));
        CLBitV(outp)
    }

    pub(crate) fn store(&self, b: &mut FunctionBuilder, _width: WidthInt, base_addr: Value) {
        // TODO: these unequal: why?
        // println!("{} sl: {}", width.div_ceil(64), self.0.len());
        // assert_eq!(width.div_ceil(64), self.0.len() as u32);
        for (oset, word) in self.0.iter().enumerate() {
            let offset = (oset * 8) as i32;
            b.ins()
                .store(MemFlagsData::trusted(), *word, base_addr, offset);
        }
    }

    pub(crate) fn lshift_const(&self, b: &mut FunctionBuilder, amt: i64) -> Self {
        // ensure shift amount will not span more than a register
        assert!(0 <= amt && amt < 64, "shift amount exceeds register width");

        // ensure that we are working on a non-empty set of registers
        assert!(self.0.len() >= 1, "register set empty");
        let shamt = b.ins().iconst(types::I64, amt);

        let carry_mask = b
            .ins()
            .iconst(types::I64, ((u64::MAX) >> (64 - amt)) as i64);

        let clear_lo_mask = b.ins().bnot(carry_mask);

        let mut outp = Vec::new();
        let first_rot = b.ins().rotl(self.0[0], shamt);
        let first_cleared = b.ins().band(first_rot, clear_lo_mask);
        let mut carry = b.ins().band(first_rot, carry_mask);
        outp.push(first_cleared);

        // looped:
        // - mask upper 'carry bits'

        if self.0.len() > 1 {
            for r in self.0.iter().skip(1) {
                let rot = b.ins().rotl(*r, shamt);
                let cleared = b.ins().band(rot, clear_lo_mask);
                let res = b.ins().bor(cleared, carry);
                carry = b.ins().band(rot, carry_mask);

                outp.push(res)
            }
        }
        outp.push(carry);
        CLBitV(outp)
    }

    // pub(crate) fn rshift_const(&self, amt: u64, signed: bool) -> Self {
    //     assert!(amt < 64);
    // }
}

impl TryFrom<&CLBitV> for Value {
    type Error = &'static str;
    fn try_from(value: &CLBitV) -> Result<Self, Self::Error> {
        assert_eq!(value.0.len(), 1);
        Ok(value.0[0])
    }
}

// shift

// extend

// concat

// slice
