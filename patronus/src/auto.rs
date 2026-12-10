// Copyright 2025-2026 Cornell University
// released under BSD 3-Clause License
// author: Kevin Laeufer <laeufer@cornell.edu>

use crate::expr::{Context, ExprRef};
use rustc_hash::FxHashMap;
use std::fmt::Debug;
use std::hash::Hash;
use std::num::{NonZeroU16, NonZeroU32};
use std::ops::Index;

/// Externally defined operation.
trait Op: Debug + Clone + Eq + Hash {
    // TODO: function to access internal expressions
}

/// An action that is taken in a particular state
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
struct Action<O: Op> {
    guard: GuardId,
    op: O,
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
struct GuardId(NonZeroU32);

impl GuardId {
    pub const FALSE: Self = GuardId(unsafe { NonZeroU32::new_unchecked(1) });
    pub const TRUE: Self = GuardId(unsafe { NonZeroU32::new_unchecked(2) });

    pub fn from_index(index: usize) -> Self {
        Self(NonZeroU32::new(index as u32 + 3).unwrap())
    }

    pub fn index(self) -> Option<usize> {
        (self.0.get() as usize).checked_sub(3)
    }
}

/// Graph based automaton.
#[derive(Debug, Clone)]
struct Auto<O: Op> {
    /// all entry points
    entries: Vec<StateId>,
    /// states which may or may not be reachable from the entries
    states: Vec<State<O>>,
}

#[derive(Debug, Clone)]
struct SymbolTable {
    by_name: FxHashMap<String, u32>,
    by_expr: FxHashMap<ExprRef, u32>,
    infos: Vec<SymbolKind>,
}

impl SymbolTable {
    fn pins(&self) -> impl Iterator<Item = &Pin> {
        self.infos.iter().flat_map(|i| {
            if let SymbolKind::Pin(p) = i {
                Some(p)
            } else {
                None
            }
        })
    }
    fn regs(&self) -> impl Iterator<Item = &Reg> {
        self.infos.iter().flat_map(|i| {
            if let SymbolKind::Reg(r) = i {
                Some(r)
            } else {
                None
            }
        })
    }
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
enum SymbolKind {
    Pin(Pin),
    Reg(Reg),
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
struct Pin {
    sym: ExprRef,
    dir: PinDir,
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub enum PinDir {
    Input,
    Output,
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
struct Reg {
    sym: ExprRef,
    init: ExprRef,
}

#[derive(Debug, Clone, Eq, PartialEq, Hash, Ord, PartialOrd)]
struct StateId(NonZeroU16);

impl StateId {
    fn from_index(index: usize) -> Self {
        Self(NonZeroU16::new(index as u16 + 1).unwrap())
    }

    fn index(&self) -> usize {
        (self.0.get() - 1) as usize
    }
}

impl<O: Op> Index<StateId> for Auto<O> {
    type Output = State<O>;

    fn index(&self, index: StateId) -> &Self::Output {
        &self.states[index.index()]
    }
}

impl<O: Op> Auto<O> {
    /// Returns true iff all edges in this automaton are steps.
    fn is_sync(&self) -> bool {
        self.states
            .iter()
            .all(|s| s.edges.iter().all(|e| e.is_step))
    }

    /// Remove all unreachable state.
    fn gc(&mut self) {
        let reachable = self.reachable_states();
        if reachable.len() < self.states.len() {
            let map = FxHashMap::from_iter(
                reachable
                    .into_iter()
                    .enumerate()
                    .map(|(new, old)| (old, StateId::from_index(new))),
            );
            todo!()
        }
    }

    fn reachable_states(&self) -> Vec<StateId> {
        todo!()
    }
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
struct State<O: Op> {
    /// outgoing edges
    edges: Vec<Edge>,
    /// actions in this state
    actions: Vec<Action<O>>,
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
struct Edge {
    dst: StateId,
    guard: GuardId,
    is_step: bool,
}

/// builds a new version of the automaton where all edges are steps
fn with_only_steps<O: Op>(a: &Auto<O>) -> Auto<O> {
    let done = a.states.iter().all(|s| s.edges.iter().all(|e| e.is_step));
    if done {
        a.clone()
    } else {
        let mut converted = vec![false; a.states.len()];
        let mut todo = vec![0];
        // TODO: how do we deal with new ids?
        // while let Some()
        todo!()
    }
}
