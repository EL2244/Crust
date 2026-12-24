-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.BackendMod
import VrfRust.AsconRing.Funs.PrimitivesSecret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::primitives::field::{impl core::ops::arith::Mul<ascon_ring_vrf::primitives::field::Gf128, ascon_ring_vrf::primitives::field::Gf128> for ascon_ring_vrf::primitives::field::Gf128}::mul]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
def _root_.ascon_ring_vrf.primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul
  (self : primitives.field.Gf128) (other : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  backend.mul self other

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::ZERO]
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.primitives.field.Gf128.ZERO : primitives.field.Gf128 := 0#u128

/-- [ascon_ring_vrf::primitives::field::{impl core::clone::Clone for ascon_ring_vrf::primitives::field::Gf128}::clone]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
def _root_.ascon_ring_vrf.primitives.field.Gf128.Insts.CoreCloneClone.clone
  (self : primitives.field.Gf128) : Result primitives.field.Gf128 := do
  ok self

/-- Trait implementation: [ascon_ring_vrf::primitives::field::{impl core::clone::Clone for ascon_ring_vrf::primitives::field::Gf128}]
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.field.Gf128.Insts.CoreCloneClone : core.clone.Clone
  primitives.field.Gf128 := {
  clone := primitives.field.Gf128.Insts.CoreCloneClone.clone
}

/-- [ascon_ring_vrf::primitives::field::{impl core::ops::arith::AddAssign<ascon_ring_vrf::primitives::field::Gf128> for ascon_ring_vrf::primitives::field::Gf128}::add_assign]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
def _root_.ascon_ring_vrf.primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign
  (self : primitives.field.Gf128) (other : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let i ← lift (self ^^^ other)
  ok i

/-- [ascon_ring_vrf::primitives::field::{impl core::ops::arith::Add<ascon_ring_vrf::primitives::field::Gf128, ascon_ring_vrf::primitives::field::Gf128> for ascon_ring_vrf::primitives::field::Gf128}::add]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
def _root_.ascon_ring_vrf.primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add
  (self : primitives.field.Gf128) (other : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let i ← lift (self ^^^ other)
  ok i

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::ONE]
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.primitives.field.Gf128.ONE : primitives.field.Gf128 := 1#u128

/-- [ascon_ring_vrf::primitives::field::{impl core::default::Default for ascon_ring_vrf::primitives::field::Gf128}::default]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
def _root_.ascon_ring_vrf.primitives.field.Gf128.Insts.CoreDefaultDefault.default
  : Result primitives.field.Gf128 := do
  ok (core.default.DefaultU128.default)

/-- Trait implementation: [ascon_ring_vrf::primitives::field::{impl core::default::Default for ascon_ring_vrf::primitives::field::Gf128}]
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.field.Gf128.Insts.CoreDefaultDefault : core.default.Default
  primitives.field.Gf128 := {
  default := primitives.field.Gf128.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [ascon_ring_vrf::primitives::field::{impl core::marker::Copy for ascon_ring_vrf::primitives::field::Gf128}]
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.field.Gf128.Insts.CoreMarkerCopy : core.marker.Copy
  primitives.field.Gf128 := {
  cloneInst := primitives.field.Gf128.Insts.CoreCloneClone
}

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::from_bit]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
def _root_.ascon_ring_vrf.primitives.field.Gf128.from_bit
  (bit : Std.U64) : Result primitives.field.Gf128 := do
  let i ← lift (UScalar.cast .U128 bit)
  ok i

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::invert]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.field.Gf128.invert_loop.body
  (iter : core.ops.range.Range Std.Usize) (square : primitives.field.Gf128)
  (product : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128 × primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some _ =>
    let square1 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul square square
    let product1 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul product
        square1
    ok (cont (iter1, square1, product1))

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::invert]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.field.Gf128.invert_loop
  (iter : core.ops.range.Range Std.Usize) (square : primitives.field.Gf128)
  (product : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, square1, product1) => primitives.field.Gf128.invert_loop.body
      iter1 square1 product1)
    (iter, square, product)

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::invert]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.field.Gf128.invert
  (self : primitives.field.Gf128) : Result primitives.field.Gf128 := do
  primitives.field.Gf128.invert_loop { start := 1#usize, «end» := 128#usize }
    self primitives.field.Gf128.ONE

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::times_bit]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
def _root_.ascon_ring_vrf.primitives.field.Gf128.times_bit
  (self : primitives.field.Gf128) (bit : Std.U64) :
  Result primitives.field.Gf128
  := do
  let i ← primitives.secret.mask bit
  let mask ← lift (UScalar.cast .U128 i)
  let i1 ← mask <<< 64#i32
  let i2 ← lift (i1 ||| mask)
  let i3 ← lift (self &&& i2)
  ok i3

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::subset_sum]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.field.Gf128.subset_sum_loop.body
  (terms : Slice Std.U128) (bits : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (sum : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize terms i
    let i2 ← bits >>> i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (i3 &&& 1#u64)
    let g ← primitives.field.Gf128.times_bit i1 i4
    let sum1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g
    ok (cont (iter1, sum1))

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::subset_sum]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.field.Gf128.subset_sum_loop
  (iter : core.ops.range.Range Std.Usize) (terms : Slice Std.U128)
  (bits : Std.U128) (sum : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, sum1) => primitives.field.Gf128.subset_sum_loop.body terms
      bits iter1 sum1)
    (iter, sum)

/-- [ascon_ring_vrf::primitives::field::{ascon_ring_vrf::primitives::field::Gf128}::subset_sum]:
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
def _root_.ascon_ring_vrf.primitives.field.Gf128.subset_sum
  (terms : Slice Std.U128) (bits : Std.U128) :
  Result primitives.field.Gf128
  := do
  let i := Slice.len terms
  primitives.field.Gf128.subset_sum_loop { start := 0#usize, «end» := i } terms
    bits primitives.field.Gf128.ZERO

end ascon_ring_vrf
