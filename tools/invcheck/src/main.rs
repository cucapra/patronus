mod witness;

use clap::Parser;
use patronus::expr::{Context, ExprRef, SerializableIrNode, TypeCheck, simple_transform_expr};
use patronus::mc::{TransitionSystemEncoding, UnrollSmtEncoding};
use patronus::smt::{BITWUZLA, Logic, Solver, SolverContext, parse_expr};
use patronus::system::TransitionSystem;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use witness::{CheckResult, Property, find_counterexample};

#[derive(Parser)]
#[command(version)]
struct Args {
    /// Path to the input BTOR2 file.
    #[arg(value_name = "BTOR2", index = 1)]
    input_file: PathBuf,

    /// Path to a file containing a single Boolean SMT-LIB expression.
    #[arg(long, value_name = "SMTLIB")]
    inv: PathBuf,
}

fn parse_inv(ctx: &mut Context, sys: &TransitionSystem, inv: &PathBuf) -> Result<ExprRef, String> {
    let input =
        std::fs::read(&inv).map_err(|e| format!("failed to read {}: {e}", inv.display()))?;
    let symbols = sys.get_name_map(&ctx);
    let invariant = parse_expr(ctx, &symbols, &input)
        .map_err(|e| format!("failed to parse {}: {e}", inv.display()))?;
    if !invariant.is_bool(&ctx) {
        Err(format!(
            "{}: expected a Boolean invariant, got {:?}",
            inv.display(),
            invariant.get_type(ctx)
        ))
    } else {
        Ok(invariant)
    }
}

fn check_implies_safe(
    ctx: &mut Context,
    sys: &TransitionSystem,
    inv: ExprRef,
    solver: &mut impl SolverContext,
) -> CheckResult {
    let Some((&first_bad, other_bads)) = sys.bad_states.split_first() else {
        return Ok(None);
    };

    solver.push()?;
    let result = (|| {
        // A nonzero step represents an arbitrary state without initial conditions.
        let step = 1;
        let mut enc = UnrollSmtEncoding::new(ctx, sys, false);
        enc.define_header(solver)?;
        enc.init_at(ctx, solver, step)?;
        for &constraint in &sys.constraints {
            solver.assert(ctx, enc.get_signal_at(ctx, constraint, step))?;
        }
        let invariant = invariant_at_step(ctx, &enc, inv, step);
        solver.assert(ctx, invariant)?;
        let mut any_bad = enc.get_signal_at(ctx, first_bad, step);
        for &bad in other_bads {
            let bad = enc.get_signal_at(ctx, bad, step);
            any_bad = ctx.or(any_bad, bad);
        }
        solver.assert(ctx, any_bad)?;
        find_counterexample(ctx, sys, solver, &enc, step..=step, Property::Safety)
    })();
    solver.pop()?;
    result
}

fn invariant_at_step(
    ctx: &mut Context,
    enc: &impl TransitionSystemEncoding,
    inv: ExprRef,
    step: u64,
) -> ExprRef {
    simple_transform_expr(ctx, inv, |ctx, e, _| {
        ctx[e].is_symbol().then(|| enc.get_signal_at(ctx, e, step))
    })
}

fn is_true_in_initial_state(
    ctx: &mut Context,
    sys: &TransitionSystem,
    inv: ExprRef,
    solver: &mut impl SolverContext,
) -> CheckResult {
    solver.push()?;
    let result = (|| {
        let mut enc = UnrollSmtEncoding::new(ctx, sys, false);
        enc.define_header(solver)?;
        enc.init_at(ctx, solver, 0)?;
        for &constraint in &sys.constraints {
            solver.assert(ctx, enc.get_signal_at(ctx, constraint, 0))?;
        }
        let initial_inv = invariant_at_step(ctx, &enc, inv, 0);
        let violation = ctx.not(initial_inv);
        solver.assert(ctx, violation)?;
        find_counterexample(ctx, sys, solver, &enc, 0..=0, Property::Invariant)
    })();
    solver.pop()?;
    result
}

fn check_inductive(
    ctx: &mut Context,
    sys: &TransitionSystem,
    inv: ExprRef,
    solver: &mut impl SolverContext,
) -> CheckResult {
    solver.push()?;

    let result = (|| {
        let mut enc = UnrollSmtEncoding::new(ctx, sys, false);
        enc.define_header(solver)?;

        // Step zero would restrict the predecessor to the system's initial states.
        enc.init_at(ctx, solver, 1)?;
        enc.unroll(ctx, solver)?;
        for step in [1, 2] {
            for &constraint in &sys.constraints {
                solver.assert(ctx, enc.get_signal_at(ctx, constraint, step))?;
            }
            let at_step = invariant_at_step(ctx, &enc, inv, step);
            let condition = if step == 1 { at_step } else { ctx.not(at_step) };
            solver.assert(ctx, condition)?;
        }
        find_counterexample(ctx, sys, solver, &enc, 1..=2, Property::Invariant)
    })();
    solver.pop()?;
    result
}

fn print_inputs(ctx: &Context, sys: &TransitionSystem, inv: ExprRef) -> std::io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    writeln!(out, "Transition system")?;
    sys.serialize(&ctx, &mut out)?;
    writeln!(out, "\nSMT formula")?;
    inv.serialize(&ctx, &mut out)?;
    out.flush()?;
    Ok(())
}

fn main() -> Result<ExitCode, Box<dyn std::error::Error>> {
    let args = Args::parse();
    let mut ctx = Context::default();
    let source = std::fs::read_to_string(&args.input_file)?;
    let name = args.input_file.file_stem().and_then(|s| s.to_str());
    let mut sys = patronus::btor2::parse_str(&mut ctx, &source, name)
        .ok_or("failed to parse input BTOR2 file")?;
    witness::restore_state_order(&mut sys, &source);
    let inv = parse_inv(&mut ctx, &sys, &args.inv)?;

    print_inputs(&ctx, &sys, inv)?;

    let mut solver = BITWUZLA.start(None)?;
    solver.set_logic(Logic::QfAbv)?;

    println!();
    let mut exit_code = ExitCode::SUCCESS;
    let mut report = |label: &str, result: CheckResult| {
        if !matches!(result, Ok(None)) {
            exit_code = ExitCode::FAILURE;
        }
        match result {
            Ok(None) => println!("{label}: true"),
            Ok(Some(witness)) => {
                println!("{label}: false");
                if let Err(error) = io::stdout().lock().write_all(&witness) {
                    eprintln!("Failed to print counterexample: {error}");
                }
            }
            Err(error) => eprintln!("{label}: {error}"),
        }
    };
    report(
        "Invariant holds in all initial states",
        is_true_in_initial_state(&mut ctx, &sys, inv, &mut solver),
    );
    report(
        "Invariant is inductive",
        check_inductive(&mut ctx, &sys, inv, &mut solver),
    );
    report(
        "Invariant implies safety",
        check_implies_safe(&mut ctx, &sys, inv, &mut solver),
    );

    Ok(exit_code)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counterexamples_use_the_failing_frames_and_source_ids() {
        let source = "\
1 sort bitvec 1
2 zero 1
3 state 1 free
4 state 1 x
5 input 1 i
6 init 1 4 2
7 next 1 4 5
8 and 1 3 4
9 bad 2
10 bad 8";
        let mut ctx = Context::default();
        let mut sys = patronus::btor2::parse_str(&mut ctx, source, None).unwrap();
        witness::restore_state_order(&mut sys, source);
        let inv = sys.get_name_map(&ctx)["x"];
        let mut solver = BITWUZLA.start(None).unwrap();
        solver.set_logic(Logic::QfAbv).unwrap();
        let text = |result: CheckResult| String::from_utf8(result.unwrap().unwrap()).unwrap();

        let initial = text(is_true_in_initial_state(&mut ctx, &sys, inv, &mut solver));
        assert!(initial.contains("sat\nb2\n#0\n"));
        assert!(initial.contains("1 0 x#0\n"));

        let step = text(check_inductive(&mut ctx, &sys, inv, &mut solver));
        assert!(step.contains("1 1 x#0\n@0\n0 0 i@0\n#1\n"));
        assert!(step.contains("1 0 x#1\n@1\n"));

        let safety = text(check_implies_safe(&mut ctx, &sys, inv, &mut solver));
        assert!(safety.starts_with("sat\nb1\n#0\n0 1 free#0\n1 1 x#0\n@0\n"));
    }
}
