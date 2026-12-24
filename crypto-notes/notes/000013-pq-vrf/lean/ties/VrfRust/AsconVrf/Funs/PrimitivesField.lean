-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBits
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::primitives::field::{impl core::ops::arith::Add<ascon_vrf::primitives::field::Gf128, ascon_vrf::primitives::field::Gf128> for ascon_vrf::primitives::field::Gf128}::add]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add
  (self : primitives.field.Gf128) (other : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let b ←
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
      self other
  ok b

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::new]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.new
  (bits : Std.U128) : Result primitives.field.Gf128 := do
  let b ← primitives.backend.chosen.Block.new bits
  ok b

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::ZERO]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.primitives.field.Gf128.ZERO : Result primitives.field.Gf128 :=
  primitives.field.Gf128.new 0#u128

/-- [ascon_vrf::primitives::field::{impl core::clone::Clone for ascon_vrf::primitives::field::Gf128}::clone]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreCloneClone.clone
  (self : primitives.field.Gf128) : Result primitives.field.Gf128 := do
  ok self

/-- Trait implementation: [ascon_vrf::primitives::field::{impl core::clone::Clone for ascon_vrf::primitives::field::Gf128}]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreCloneClone : core.clone.Clone
  primitives.field.Gf128 := {
  clone := primitives.field.Gf128.Insts.CoreCloneClone.clone
}

/-- [ascon_vrf::primitives::field::{impl core::ops::arith::AddAssign<ascon_vrf::primitives::field::Gf128> for ascon_vrf::primitives::field::Gf128}::add_assign]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign
  (self : primitives.field.Gf128) (other : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add self other

/-- Trait implementation: [ascon_vrf::primitives::field::{impl core::marker::Copy for ascon_vrf::primitives::field::Gf128}]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreMarkerCopy : core.marker.Copy
  primitives.field.Gf128 := {
  cloneInst := primitives.field.Gf128.Insts.CoreCloneClone
}

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::ONE]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.primitives.field.Gf128.ONE : Result primitives.field.Gf128 :=
  primitives.field.Gf128.new 1#u128

/-- [ascon_vrf::primitives::field::{impl core::ops::arith::Mul<ascon_vrf::primitives::field::Gf128, ascon_vrf::primitives::field::Gf128> for ascon_vrf::primitives::field::Gf128}::mul]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul
  (self : primitives.field.Gf128) (other : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let b ← primitives.backend.chosen.field_mul self other
  ok b

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::dot]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.primitives.field.Gf128.dot_loop.body
  (a : Slice primitives.field.Gf128) (b : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize) (sum : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let g ← Slice.index_usize a i
    let g1 ← Slice.index_usize b i
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g g1
    let sum1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g2
    ok (cont (iter1, sum1))

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::dot]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[rust_loop]
def _root_.ascon_vrf.primitives.field.Gf128.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice primitives.field.Gf128)
  (b : Slice primitives.field.Gf128) (sum : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, sum1) => primitives.field.Gf128.dot_loop.body a b iter1 sum1)
    (iter, sum)

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::dot]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.dot
  (a : Slice primitives.field.Gf128) (b : Slice primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  massert (i = i1)
  let sum ← primitives.field.Gf128.ZERO
  let i2 := Slice.len a
  primitives.field.Gf128.dot_loop { start := 0#usize, «end» := i2 } a b sum

/-- [ascon_vrf::primitives::field::{impl core::convert::From<bool> for ascon_vrf::primitives::field::Gf128}::from]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreConvertFromBool.from
  (bit : Bool) : Result primitives.field.Gf128 := do
  let i ← lift (UScalar.cast_fromBool .U128 bit)
  primitives.field.Gf128.new i

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::invert]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.primitives.field.Gf128.invert_loop.body
  (iter : core.ops.range.Range Std.I32) (square : primitives.field.Gf128)
  (power : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × primitives.field.Gf128
    × primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done power)
  | some _ =>
    let square1 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul square square
    let power1 ←
      primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul power square1
    ok (cont (iter1, square1, power1))

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::invert]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[rust_loop]
def _root_.ascon_vrf.primitives.field.Gf128.invert_loop
  (iter : core.ops.range.Range Std.I32) (square : primitives.field.Gf128)
  (power : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, square1, power1) => primitives.field.Gf128.invert_loop.body
      iter1 square1 power1)
    (iter, square, power)

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::invert]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.invert
  (self : primitives.field.Gf128) : Result primitives.field.Gf128 := do
  let power ← primitives.field.Gf128.ONE
  primitives.field.Gf128.invert_loop { start := 0#i32, «end» := 127#i32 } self
    power

/-- [ascon_vrf::primitives::field::{impl core::ops::arith::Mul<bool, ascon_vrf::primitives::field::Gf128> for ascon_vrf::primitives::field::Gf128}::mul]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreOpsArithMulBoolGf128.mul
  (self : primitives.field.Gf128) (bit : Bool) :
  Result primitives.field.Gf128
  := do
  let i ← primitives.bits.mask bit
  let b ← primitives.backend.chosen.Block.new i
  let b1 ←
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitAndBlockBlock.bitand
      self b
  ok b1

/-- [ascon_vrf::primitives::field::{ascon_vrf::primitives::field::Gf128}::bits]:
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
def _root_.ascon_vrf.primitives.field.Gf128.bits
  (self : primitives.field.Gf128) : Result Std.U128 := do
  primitives.backend.chosen.Block.bits self

/-- Trait implementation: [ascon_vrf::primitives::field::{impl core::convert::From<bool> for ascon_vrf::primitives::field::Gf128}]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreConvertFromBool : core.convert.From
  primitives.field.Gf128 Bool := {
  «from» := primitives.field.Gf128.Insts.CoreConvertFromBool.from
}

/-- Trait implementation: [ascon_vrf::primitives::field::{impl core::ops::arith::Add<ascon_vrf::primitives::field::Gf128, ascon_vrf::primitives::field::Gf128> for ascon_vrf::primitives::field::Gf128}]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128 : core.ops.arith.Add
  primitives.field.Gf128 primitives.field.Gf128 primitives.field.Gf128 := {
  add := primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add
}

/-- Trait implementation: [ascon_vrf::primitives::field::{impl core::ops::arith::AddAssign<ascon_vrf::primitives::field::Gf128> for ascon_vrf::primitives::field::Gf128}]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128 :
  core.ops.arith.AddAssign primitives.field.Gf128 primitives.field.Gf128 := {
  add_assign :=
    primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign
}

/-- Trait implementation: [ascon_vrf::primitives::field::{impl core::ops::arith::Mul<ascon_vrf::primitives::field::Gf128, ascon_vrf::primitives::field::Gf128> for ascon_vrf::primitives::field::Gf128}]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128 : core.ops.arith.Mul
  primitives.field.Gf128 primitives.field.Gf128 primitives.field.Gf128 := {
  mul := primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul
}

/-- Trait implementation: [ascon_vrf::primitives::field::{impl core::ops::arith::Mul<bool, ascon_vrf::primitives::field::Gf128> for ascon_vrf::primitives::field::Gf128}]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.field.Gf128.Insts.CoreOpsArithMulBoolGf128 : core.ops.arith.Mul
  primitives.field.Gf128 Bool primitives.field.Gf128 := {
  mul := primitives.field.Gf128.Insts.CoreOpsArithMulBoolGf128.mul
}

end ascon_vrf
