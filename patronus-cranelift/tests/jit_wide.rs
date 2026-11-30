use patronus::btor2;
use patronus::expr::Context;
use patronus::sim::Simulator;

use patronus::sim::InitKind;

use patronus_cranelift::JITEngine;

// slice, concat, mask, extend

// slice strategy:
// big consth -> generate btor program to slice, apply as output
// const SLICE_PROG: &str = ;

#[test]
fn jit_slice() {
    let mut ctx = Context::default();
    let c_width = 20;
    let c = 123;
    let slice_width = 8;
    let lo = 1;
    let hi = 8;

    let slice_t = format!(
        r"1 sort bitvec {}
        2 consth 1 {:x}
        3 sort bitvec {}
        4 state 3
        5 zero 3

        6 init 3 4 5
        7 slice 3 2 {} {}
        8 next 3 4 7
",
        c_width, c, slice_width, hi, lo
    );
    let sys = btor2::parse_str(&mut ctx, &slice_t, Some("slice_test")).unwrap();
    let measure_state = sys.states[0].symbol;
    let mut sim = JITEngine::new(&ctx, &sys);

    // init
    sim.init(InitKind::Zero);
    assert_eq!(sim.get(measure_state).try_into_u64().unwrap(), 0);

    // step 1
    sim.step();
    // assert_eq!(sim.get(measure_state).try_into_u64().unwrap(), res);
}

// concat: generate random values of random lengths, attach

// mask: random value, random mask width

// extend: ??
