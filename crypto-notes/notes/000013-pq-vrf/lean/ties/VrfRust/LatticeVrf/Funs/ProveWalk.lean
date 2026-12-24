-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Ct
import VrfRust.LatticeVrf.Funs.ExpandMessage
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.ProveGauss
import VrfRust.LatticeVrf.Funs.ProveState
import VrfRust.LatticeVrf.Funs.Tables
import VrfRust.LatticeVrf.Funs.U256
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::prove::walk::TERMS]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.prove.walk.TERMS : Std.Usize := 24#usize

/-- [lattice_vrf::prove::walk::{impl core::ops::arith::Mul<lattice_vrf::prove::walk::Fraction, lattice_vrf::prove::walk::Fraction> for lattice_vrf::prove::walk::Fraction}::mul]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction.mul
  (self : prove.walk.Fraction) (other : prove.walk.Fraction) :
  Result prove.walk.Fraction
  := do
  let u ← u256.U256.product self other
  ok u.high

/-- [lattice_vrf::prove::walk::{impl core::ops::arith::Add<lattice_vrf::prove::walk::Fraction, lattice_vrf::prove::walk::Fraction> for lattice_vrf::prove::walk::Fraction}::add]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreOpsArithAddFractionFraction.add
  (self : prove.walk.Fraction) (other : prove.walk.Fraction) :
  Result prove.walk.Fraction
  := do
  let i ← lift (core.num.U128.wrapping_add self other)
  ok i

/-- [lattice_vrf::prove::walk::{lattice_vrf::prove::walk::Fraction}::is_below]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.Fraction.is_below
  (self : prove.walk.Fraction) (other : prove.walk.Fraction) :
  Result ct.Choice
  := do
  let u ← u256.U256.Insts.CoreConvertFromU128.from self
  let u1 ← u256.U256.Insts.CoreConvertFromU128.from other
  let difference ← u256.U256.Insts.CoreOpsArithSubU256U256.sub u u1
  let i ← lift (UScalar.hcast .I64 difference.high)
  ct.Choice.negative i

/-- [lattice_vrf::prove::walk::{impl core::ops::arith::Sub<lattice_vrf::prove::walk::Fraction, lattice_vrf::prove::walk::Fraction> for lattice_vrf::prove::walk::Fraction}::sub]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreOpsArithSubFractionFraction.sub
  (self : prove.walk.Fraction) (other : prove.walk.Fraction) :
  Result prove.walk.Fraction
  := do
  let i ← lift (core.num.U128.wrapping_sub self other)
  ok i

/-- [lattice_vrf::prove::walk::{lattice_vrf::prove::walk::Fraction}::select]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.Fraction.select
  (choice : ct.Choice) (if_true : prove.walk.Fraction)
  (if_false : prove.walk.Fraction) :
  Result prove.walk.Fraction
  := do
  let i ← ct.Choice.select_u128 choice if_true if_false
  ok i

/-- [lattice_vrf::prove::walk::{lattice_vrf::prove::walk::Fraction}::ALMOST_ONE]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.prove.walk.Fraction.ALMOST_ONE : prove.walk.Fraction := core.num.U128.MAX

/-- [lattice_vrf::prove::walk::decay]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.walk.decay_loop.body
  (t : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (product : prove.walk.Fraction) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prove.walk.Fraction)
    prove.walk.Fraction)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some i =>
    let i1 ← lift (IScalar.hcast .U64 t)
    let i2 ← i1 >>> i
    let bit ← ct.Choice.odd i2
    let i3 ← Array.index_usize tables.DECAY_FACTORS i
    let f ← prove.walk.Fraction.select bit i3 prove.walk.Fraction.ALMOST_ONE
    let product1 ←
      prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction.mul product f
    ok (cont (iter1, product1))

/-- [lattice_vrf::prove::walk::decay]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.walk.decay_loop
  (iter : core.ops.range.Range Std.Usize) (t : Std.I64)
  (product : prove.walk.Fraction) :
  Result prove.walk.Fraction
  := do
  loop
    (fun (iter1, product1) => prove.walk.decay_loop.body t iter1 product1)
    (iter, product)

/-- [lattice_vrf::prove::walk::decay]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.decay (t : Std.I64) : Result prove.walk.Fraction := do
  let s ← lift (Array.to_slice tables.DECAY_FACTORS)
  let i := Slice.len s
  prove.walk.decay_loop { start := 0#usize, «end» := i } t
    prove.walk.Fraction.ALMOST_ONE

/-- [lattice_vrf::prove::walk::alternating_sum]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.walk.alternating_sum_loop.body
  (ratio_of_ratios : prove.walk.Fraction)
  (iter : core.ops.range.Range Std.Usize) (sum : prove.walk.Fraction)
  (term : prove.walk.Fraction) (ratio : prove.walk.Fraction) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prove.walk.Fraction ×
    prove.walk.Fraction × prove.walk.Fraction) prove.walk.Fraction)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some n =>
    let i ← n % 2#usize
    let sum1 ←
      if i = 0#usize
      then
        prove.walk.Fraction.Insts.CoreOpsArithAddFractionFraction.add sum term
      else
        prove.walk.Fraction.Insts.CoreOpsArithSubFractionFraction.sub sum term
    let term1 ←
      prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction.mul term ratio
    let ratio1 ←
      prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction.mul ratio
        ratio_of_ratios
    ok (cont (iter1, sum1, term1, ratio1))

/-- [lattice_vrf::prove::walk::alternating_sum]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.walk.alternating_sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (ratio_of_ratios : prove.walk.Fraction) (sum : prove.walk.Fraction)
  (term : prove.walk.Fraction) (ratio : prove.walk.Fraction) :
  Result prove.walk.Fraction
  := do
  loop
    (fun (iter1, sum1, term1, ratio1) => prove.walk.alternating_sum_loop.body
      ratio_of_ratios iter1 sum1 term1 ratio1)
    (iter, sum, term, ratio)

/-- [lattice_vrf::prove::walk::alternating_sum]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.alternating_sum
  (first : prove.walk.Fraction) (zeroth : prove.walk.Fraction) :
  Result prove.walk.Fraction
  := do
  let ratio_of_ratios ←
    prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction.mul zeroth zeroth
  let ratio ←
    prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction.mul first zeroth
  prove.walk.alternating_sum_loop
    { start := 0#usize, «end» := prove.walk.TERMS } ratio_of_ratios 0#u128
    first ratio

/-- [lattice_vrf::prove::walk::{lattice_vrf::prove::walk::Odds}::new]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.Odds.new
  (projection : Std.I64) (norm : Std.I64) : Result prove.walk.Odds := do
  let c ← ct.Choice.negative projection
  let i ← -. projection
  let size ← ct.Choice.select c i projection
  let i1 ← projection - norm
  let c1 ← ct.Choice.negative i1
  let i2 ← projection + norm
  let c2 ← ct.Choice.negative i2
  let c3 ← ct.Choice.Insts.CoreOpsBitNotChoice.not c2
  let is_central ← ct.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand c1 c3
  let one ← prove.walk.decay norm
  let i3 ← norm + size
  let i4 ← 2#i64 * i3
  let f ← prove.walk.decay i4
  let away ← prove.walk.alternating_sum f one
  let i5 ← norm - size
  let i6 ← 2#i64 * i5
  let f1 ← prove.walk.decay i6
  let central_back ← prove.walk.alternating_sum f1 one
  let f2 ←
    prove.walk.Fraction.Insts.CoreOpsArithSubFractionFraction.sub one away
  let f3 ← prove.walk.Fraction.select is_central central_back f2
  let i7 ← one >>> params.MU_BITS
  let f4 ← prove.walk.Fraction.Insts.CoreOpsArithAddFractionFraction.add one i7
  ok { away, back := f3, total := f4 }

/-- [lattice_vrf::prove::walk::walk]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.walk.walk_loop.body
  (challenge : expand.message.Challenge) (norm : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (state : prove.state.State)
  (coins : hash.Stream) (direction : prove.state.State) (survived : ct.Choice)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prove.state.State ×
    hash.Stream × prove.state.State × ct.Choice) (ct.Choice × prove.state.State
    × hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (survived, state, coins))
  | some j =>
    let projection ← prove.state.State.inner_product state direction
    let odds ← prove.walk.Odds.new projection norm
    let (i, coins1) ← prove.gauss.coin coins
    let u ←
      prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction.mul i
        odds.total
    let c ← ct.Choice.negative projection
    let outwards ← ct.Choice.select c (-1)#i64 1#i64
    let c1 ← prove.walk.Fraction.is_below u odds.away
    let i1 ← -. outwards
    let step ← ct.Choice.select c1 outwards i1
    let bit ← expand.message.Challenge.bit challenge j
    let c2 ← ct.Choice.Insts.CoreOpsBitNotChoice.not bit
    let f ←
      prove.walk.Fraction.Insts.CoreOpsArithAddFractionFraction.add odds.away
        odds.back
    let c3 ← prove.walk.Fraction.is_below u f
    let c4 ← ct.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor c2 c3
    let survived1 ←
      ct.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand survived c4
    let i2 ← ct.Choice.select bit step 0#i64
    let i3 ← lift (IScalar.cast .I32 i2)
    let state1 ← prove.state.State.add_multiple state i3 direction
    let direction1 ← prove.state.State.multiply_by_x direction
    ok (cont (iter1, state1, coins1, direction1, survived1))

/-- [lattice_vrf::prove::walk::walk]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.walk.walk_loop
  (iter : core.ops.range.Range Std.Usize) (state : prove.state.State)
  (challenge : expand.message.Challenge) (coins : hash.Stream) (norm : Std.I64)
  (direction : prove.state.State) (survived : ct.Choice) :
  Result (ct.Choice × prove.state.State × hash.Stream)
  := do
  loop
    (fun (iter1, state1, coins1, direction1, survived1) =>
      prove.walk.walk_loop.body challenge norm iter1 state1 coins1 direction1
      survived1)
    (iter, state, coins, direction, survived)

/-- [lattice_vrf::prove::walk::walk]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.walk
  (state : prove.state.State) (movement : prove.state.State)
  (challenge : expand.message.Challenge) (coins : hash.Stream) :
  Result (ct.Choice × prove.state.State × hash.Stream)
  := do
  let norm ← prove.state.State.inner_product movement movement
  let direction ← prove.state.State.Insts.CoreCloneClone.clone movement
  prove.walk.walk_loop { start := 0#usize, «end» := params.TESTS } state
    challenge coins norm direction ct.Choice.TRUE

/-- [lattice_vrf::prove::walk::{impl core::clone::Clone for lattice_vrf::prove::walk::Fraction}::clone]:
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreCloneClone.clone
  (self : prove.walk.Fraction) : Result prove.walk.Fraction := do
  ok self

/-- Trait implementation: [lattice_vrf::prove::walk::{impl core::clone::Clone for lattice_vrf::prove::walk::Fraction}]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreCloneClone : core.clone.Clone
  prove.walk.Fraction := {
  clone := prove.walk.Fraction.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [lattice_vrf::prove::walk::{impl core::marker::Copy for lattice_vrf::prove::walk::Fraction}]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreMarkerCopy : core.marker.Copy
  prove.walk.Fraction := {
  cloneInst := prove.walk.Fraction.Insts.CoreCloneClone
}

/-- Trait implementation: [lattice_vrf::prove::walk::{impl core::ops::arith::Add<lattice_vrf::prove::walk::Fraction, lattice_vrf::prove::walk::Fraction> for lattice_vrf::prove::walk::Fraction}]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreOpsArithAddFractionFraction :
  core.ops.arith.Add prove.walk.Fraction prove.walk.Fraction
  prove.walk.Fraction := {
  add := prove.walk.Fraction.Insts.CoreOpsArithAddFractionFraction.add
}

/-- Trait implementation: [lattice_vrf::prove::walk::{impl core::ops::arith::Sub<lattice_vrf::prove::walk::Fraction, lattice_vrf::prove::walk::Fraction> for lattice_vrf::prove::walk::Fraction}]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreOpsArithSubFractionFraction :
  core.ops.arith.Sub prove.walk.Fraction prove.walk.Fraction
  prove.walk.Fraction := {
  sub := prove.walk.Fraction.Insts.CoreOpsArithSubFractionFraction.sub
}

/-- Trait implementation: [lattice_vrf::prove::walk::{impl core::ops::arith::Mul<lattice_vrf::prove::walk::Fraction, lattice_vrf::prove::walk::Fraction> for lattice_vrf::prove::walk::Fraction}]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction :
  core.ops.arith.Mul prove.walk.Fraction prove.walk.Fraction
  prove.walk.Fraction := {
  mul := prove.walk.Fraction.Insts.CoreOpsArithMulFractionFraction.mul
}

end lattice_vrf
