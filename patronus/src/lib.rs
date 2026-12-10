// Copyright 2023 The Regents of the University of California
// released under BSD 3-Clause License
// author: Kevin Laeufer <laeufer@berkeley.edu>
#[macro_use]
extern crate lazy_static;
extern crate core;

mod auto;
pub mod btor2;
pub mod expr;
pub mod mc;
pub mod sim;
pub mod smt;
pub mod system;

pub const VERSION: Option<&str> = option_env!("CARGO_PKG_VERSION");
