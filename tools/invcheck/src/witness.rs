use baa::{ArrayOps, BitVecOps, BitVecValue, SparseArrayValue, Value};
use patronus::btor2::print_witness_init_value;
use patronus::expr::Context;
use patronus::mc::{InitValue, TransitionSystemEncoding, get_smt_value};
use patronus::smt::{CheckSatResponse, SolverContext};
use patronus::system::{State, TransitionSystem};
use std::collections::HashSet;
use std::io::{self, Write};
use std::ops::RangeInclusive;

/// A satisfiable violation carries its formatted BTOR2 witness.
pub type CheckResult = Result<Option<Vec<u8>>, Box<dyn std::error::Error>>;

pub enum Property {
    Invariant,
    Safety,
}

/// The BTOR2 parser appends states without init or next to the input list.
/// Witness IDs, however, index the state and input declarations in the source.
pub fn restore_state_order(sys: &mut TransitionSystem, source: &str) {
    let mut states = Vec::new();
    let mut updated = HashSet::new();
    for line in source.lines() {
        let mut fields = line.split(';').next().unwrap().split_ascii_whitespace();
        let id = fields.next();
        match fields.next() {
            Some("state") => states.push(id.unwrap().parse::<u32>().unwrap()),
            Some("init" | "next") => {
                updated.insert(fields.nth(1).unwrap().parse::<u32>().unwrap());
            }
            _ => {}
        }
    }
    let demoted = states.len() - sys.states.len();
    if demoted > 0 {
        let mut inputs = sys.inputs.split_off(sys.inputs.len() - demoted).into_iter();
        let mut retained = std::mem::take(&mut sys.states).into_iter();
        sys.states = states
            .into_iter()
            .map(|id| {
                if updated.contains(&id) {
                    retained.next().unwrap()
                } else {
                    State {
                        symbol: inputs.next().unwrap(),
                        init: None,
                        next: None,
                    }
                }
            })
            .collect();
    }
}

pub fn find_counterexample(
    ctx: &mut Context,
    sys: &TransitionSystem,
    solver: &mut impl SolverContext,
    enc: &impl TransitionSystemEncoding,
    steps: RangeInclusive<u64>,
    property: Property,
) -> CheckResult {
    match solver.check_sat()? {
        CheckSatResponse::Unsat => return Ok(None),
        CheckSatResponse::Unknown => return Err("solver returned unknown".into()),
        CheckSatResponse::Sat => {}
    }

    let mut out = Vec::new();
    match property {
        Property::Invariant => {
            // Treat a false invariant as one extra bad property after the model's own.
            let id = sys.bad_states.len();
            writeln!(out, "; b{id} denotes the negated invariant")?;
            writeln!(out, "sat\nb{id}")?;
        }
        Property::Safety => {
            writeln!(out, "sat")?;
            let mut failed = Vec::new();
            for (id, &bad) in sys.bad_states.iter().enumerate() {
                let signal = enc.get_signal_at(ctx, bad, *steps.end());
                if let Value::BitVec(value) = get_smt_value(ctx, solver, signal)?
                    && !value.is_zero()
                {
                    failed.push(format!("b{id}"));
                }
            }
            writeln!(out, "{}", failed.join(" "))?;
        }
    }

    for (frame, step) in steps.enumerate() {
        if !sys.states.is_empty() {
            writeln!(out, "#{frame}")?;
            let suffix = format!("#{frame}");
            for (id, state) in sys.states.iter().enumerate() {
                let signal = enc.get_signal_at(ctx, state.symbol, step);
                let value = get_smt_value(ctx, solver, signal)?;
                let name = ctx.get_symbol_name(state.symbol).unwrap();
                write_assignment(&mut out, value, name, id, &suffix)?;
            }
        }
        writeln!(out, "@{frame}")?;
        let suffix = format!("@{frame}");
        for (id, &input) in sys.inputs.iter().enumerate() {
            let signal = enc.get_signal_at(ctx, input, step);
            let value = get_smt_value(ctx, solver, signal)?;
            let name = ctx.get_symbol_name(input).unwrap();
            write_assignment(&mut out, value, name, id, &suffix)?;
        }
    }
    writeln!(out, ".")?;
    Ok(Some(out))
}

fn write_assignment(
    out: &mut impl Write,
    value: Value,
    name: &str,
    id: usize,
    suffix: &str,
) -> io::Result<()> {
    let assignment = match value {
        Value::BitVec(bits) => InitValue::BitVec(bits),
        Value::Array(array) => {
            let sparse = SparseArrayValue::from(&array);
            let mut indices: Vec<_> = sparse
                .non_default_entries()
                .map(|(index, _)| index)
                .collect();
            let default = sparse.default();
            if !default.is_zero() {
                // Use btormc's wildcard notation for a nonzero default.
                writeln!(out, "{id} [*] {} {name}{suffix}", default.to_bit_str())?;
            } else if indices.is_empty() {
                indices.push(BitVecValue::zero(array.index_width()));
            }
            InitValue::Array(array, indices)
        }
    };
    print_witness_init_value(out, &assignment, name, id, suffix)
}
