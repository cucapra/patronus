use patronus::btor2;
use patronus::expr::Context;
use patronus::sim::Simulator;

use patronus::sim::InitKind;

use patronus_cranelift::JITEngine;

use baa::*;
use proptest::prelude::*;
// slice, concat, mask, extend

fn single_step_test(program: &str, inps: Vec<BitVecValue>) -> Value {
    let mut ctx = Context::default();
    let sys = btor2::parse_str(&mut ctx, &program, Some("btor test")).unwrap();
    let measure_state = sys.states[0].symbol;
    let mut sim = JITEngine::new(&ctx, &sys);

    sim.init(InitKind::Zero);
    for (idx, input) in sys.inputs.iter().enumerate() {
        sim.set(*input, &inps[idx])
    }

    assert_eq!(sim.get(measure_state).try_into_u64().unwrap(), 0);

    sim.step();
    sim.get(measure_state)
}

// TODO: when larger widths are supported, include those

fn wide_bit_arg() -> impl Strategy<Value = String> {
    "[01]{64, 256}"
}

fn bit_str_arg() -> impl Strategy<Value = String> {
    "[01]{1,64}"
}

// concat arguments need to be smaller with the currently supported set of lengths
fn concat_arg() -> impl Strategy<Value = String> {
    "[01]{1,32}"
}

// returns bitstring, hi, lo
fn slice_args() -> impl Strategy<Value = (String, WidthInt, WidthInt)> {
    bit_str_arg()
        .prop_flat_map(|bits: String| {
            let len = std::cmp::max(bits.len(), 1);
            (Just(bits), 0..(len as WidthInt))
        })
        .prop_flat_map(|(bits, msb)| (Just(bits), Just(msb), 0..(msb + 1)))
}

fn do_test_slice(src: &str, hi: WidthInt, lo: WidthInt) {
    assert!(
        !src.is_empty(),
        "slice only works with vectors that are at least 1-bit!"
    );
    let src_value = BitVecValue::from_bit_str(src).unwrap();
    assert!(hi >= lo);
    assert!(hi < src_value.width());
    let expc = src_value.slice(hi, lo);

    let c_width = src_value.width();
    let slice_width = hi - lo + 1;

    let slice_t = format!(
        r"1 sort bitvec {}
        2 input 1 x
        3 sort bitvec {}
        4 state 3
        5 zero 3

        6 init 3 4 5
        7 slice 3 2 {} {}
        8 next 3 4 7
",
        c_width, slice_width, hi, lo
    );

    let input_set = vec![src_value];

    let res = single_step_test(&slice_t, input_set);
    let Value::BitVec(b) = res else {
        panic!("did not get bitvec out of slice")
    };
    assert_eq!(b.to_bit_str(), expc.to_bit_str());
}

fn do_test_concat(a: &str, b: &str) {
    let a_value = BitVecValue::from_bit_str(a).unwrap();
    let b_value = BitVecValue::from_bit_str(b).unwrap();
    let expc = a_value.concat(&b_value);

    let tot_width = expc.width();

    let concat_t = format!(
        r"1 sort bitvec {}
        2 input 1 a
        3 sort bitvec {}
        4 input 3 b

        5 sort bitvec {}
        6 state 5
        7 zero 5

        8 init 5 6 7
        9 concat 5 2 4
        10 next 5 6 9
",
        a_value.width(),
        b_value.width(),
        tot_width
    );

    let input_set = vec![a_value, b_value];

    let res = single_step_test(&concat_t, input_set);
    let Value::BitVec(b) = res else {
        panic!("did not get bitvec out of concat")
    };
    assert_eq!(b.to_bit_str(), expc.to_bit_str());
}

fn do_test_ext(src: &str, by: WidthInt, signed: bool) {
    assert!(
        !src.is_empty(),
        "extension only works with vectors that are at least 1-bit!"
    );

    let src_value = BitVecValue::from_bit_str(src).unwrap();
    let expc = if signed {
        src_value.sign_extend(by)
    } else {
        src_value.zero_extend(by)
    };
    let op = if signed { "sext" } else { "uext" };

    let c_width = src_value.width();
    let out_width = c_width + by;

    let slice_t = format!(
        r"1 sort bitvec {}
        2 input 1 x
        3 sort bitvec {}
        4 state 3
        5 zero 3

        6 init 3 4 5
        7 {} 3 2 {}
        8 next 3 4 7
",
        c_width, out_width, op, by
    );

    let input_set = vec![src_value];

    let res = single_step_test(&slice_t, input_set);
    let Value::BitVec(b) = res else {
        panic!("did not get bitvec out of slice")
    };
    assert_eq!(b.to_bit_str(), expc.to_bit_str());
}

fn do_test_shift(src: &str, by: WidthInt, is_left: bool, is_signed: bool) {
    if is_left {
        assert!(!is_signed);
    }
    assert!(
        !src.is_empty(),
        "shifts only work with vectors that are at least 1-bit!"
    );
    let src_value = BitVecValue::from_bit_str(src).unwrap();
    let shamt = BitVecValue::from_u64(by as u64, src_value.width());
    let expc = if is_left {
        src_value.shift_left(&shamt)
    } else if is_signed {
        src_value.arithmetic_shift_right(&shamt)
    } else {
        src_value.shift_right(&shamt)
    };
    let op = if is_left {
        "sll"
    } else if is_signed {
        "sra"
    } else {
        "srl"
    };

    let slice_t = format!(
        r"1 sort bitvec {}
        2 input 1 x
        3 consth 1 {}

        4 state 1
        5 zero 1

        6 init 1 4 5
        7 {} 1 2 3
        9 next 1 4 7
",
        src_value.width(),
        shamt.to_hex_str(),
        op
    );

    let input_set = vec![src_value];

    let res = single_step_test(&slice_t, input_set);
    let Value::BitVec(b) = res else {
        panic!("did not get bitvec out of slice")
    };
    assert_eq!(b.to_bit_str(), expc.to_bit_str());
}

#[test]
fn wide_lshift() {
    do_test_shift(
        "01010101010101010101010101010101010101010101010101010101010101010101010101010101",
        3,
        true,
        false,
    )
}

proptest! {
    #[test]
    fn prop_test_slice((s, msb, lsb) in slice_args()){
        do_test_slice(&s, msb, lsb)
    }

    #[test]
    fn prop_test_concat(a in concat_arg(), b in concat_arg()){
        do_test_concat(&a, &b);
    }

    #[test]
    fn prop_test_uext(a in concat_arg(), b in 0..(32 as WidthInt)){
        do_test_ext(&a, b, false)
    }

    #[test]
    fn prop_test_sext(a in concat_arg(), b in 0..(32 as WidthInt)){
        do_test_ext(&a, b, true)
    }

    // we reuse the slice_args generator because the msb field will also return valid shift amounts. may warrant changing in the future.
    #[test]
    fn prop_test_sra((s, amt, _) in slice_args()){
        do_test_shift(&s, amt, false, true);
    }


}

// concat: generate random values of random lengths, attach

// mask: random value, random mask width

// extend: ??
