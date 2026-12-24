-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::ring::field::{impl core::ops::arith::Mul<lattice_vrf::ring::field::Constant, lattice_vrf::ring::field::Fq> for lattice_vrf::ring::field::Fq}::mul]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Fq.Insts.CoreOpsArithMulConstantFq.mul
  (self : ring.field.Fq) (w : ring.field.Constant) : Result ring.field.Fq := do
  let i ← lift (IScalar.cast .I128 self)
  let i1 ← lift (IScalar.cast .I128 w.ratio)
  let i2 ← i * i1
  let i3 ← i2 >>> 64#i32
  let quotient ← lift (IScalar.cast .I64 i3)
  let product ← lift (core.num.I64.wrapping_mul self w.value)
  let i4 ← lift (core.num.I64.wrapping_mul quotient params.PRIME)
  let i5 ← lift (core.num.I64.wrapping_sub product i4)
  ok i5

/-- [lattice_vrf::ring::field::{impl core::ops::arith::Sub<lattice_vrf::ring::field::Fq, lattice_vrf::ring::field::Fq> for lattice_vrf::ring::field::Fq}::sub]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Fq.Insts.CoreOpsArithSubFqFq.sub
  (self : ring.field.Fq) (other : ring.field.Fq) : Result ring.field.Fq := do
  let i ← self - other
  ok i

/-- [lattice_vrf::ring::field::{impl core::ops::arith::Add<lattice_vrf::ring::field::Fq, lattice_vrf::ring::field::Fq> for lattice_vrf::ring::field::Fq}::add]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Fq.Insts.CoreOpsArithAddFqFq.add
  (self : ring.field.Fq) (other : ring.field.Fq) : Result ring.field.Fq := do
  let i ← self + other
  ok i

/-- [lattice_vrf::ring::centre]:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
def _root_.lattice_vrf.ring.centre (x : Std.I64) : Result Std.I64 := do
  let i ← params.PRIME / 2#i64
  let i1 ← i - x
  let i2 ← i1 >>> 63#i32
  let i3 ← lift (i2 &&& params.PRIME)
  x - i3

/-- [lattice_vrf::ring::field::{lattice_vrf::ring::field::Constant}::new]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Constant.new (w : Std.I64) : Result ring.field.Constant := do
  let value ← ring.centre w
  let i ← lift (IScalar.cast .I128 value)
  let i1 ← i <<< 64#i32
  let i2 ← lift (IScalar.cast .I128 params.PRIME)
  let i3 ← i1 / i2
  let ratio ← lift (IScalar.cast .I64 i3)
  ok { value, ratio }

/-- [lattice_vrf::ring::field::{impl core::clone::Clone for lattice_vrf::ring::field::Constant}::clone]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Constant.Insts.CoreCloneClone.clone
  (self : ring.field.Constant) : Result ring.field.Constant := do
  ok self

/-- Trait implementation: [lattice_vrf::ring::field::{impl core::clone::Clone for lattice_vrf::ring::field::Constant}]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.field.Constant.Insts.CoreCloneClone : core.clone.Clone
  ring.field.Constant := {
  clone := ring.field.Constant.Insts.CoreCloneClone.clone
}

/-- [lattice_vrf::ring::field::{lattice_vrf::ring::field::Fq}::ZERO]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.ring.field.Fq.ZERO : ring.field.Fq := 0#i64

/-- [lattice_vrf::ring::field::{impl core::clone::Clone for lattice_vrf::ring::field::Fq}::clone]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Fq.Insts.CoreCloneClone.clone
  (self : ring.field.Fq) : Result ring.field.Fq := do
  ok self

/-- Trait implementation: [lattice_vrf::ring::field::{impl core::clone::Clone for lattice_vrf::ring::field::Fq}]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.field.Fq.Insts.CoreCloneClone : core.clone.Clone ring.field.Fq := {
  clone := ring.field.Fq.Insts.CoreCloneClone.clone
}

/-- [lattice_vrf::ring::raise]:
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
def _root_.lattice_vrf.ring.raise (x : Std.I64) : Result Std.I64 := do
  let i ← x >>> 63#i32
  let i1 ← lift (i &&& params.PRIME)
  x + i1

/-- [lattice_vrf::ring::field::{lattice_vrf::ring::field::Fq}::canonical]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Fq.canonical (self : ring.field.Fq) : Result Std.I64 := do
  let i ← 1#i64 <<< 47#i32
  let i1 ← self + i
  let quotient ← i1 >>> 48#i32
  let i2 ← quotient * params.PRIME
  let i3 ← self - i2
  ring.raise i3

/-- [lattice_vrf::ring::field::{lattice_vrf::ring::field::Accumulator}::finish::TWO_TO_48]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.ring.field.Accumulator.finish.TWO_TO_48 : Result ring.field.Constant := do
  let i ← 1#i64 <<< 48#i32
  let i1 ← i - params.PRIME
  ring.field.Constant.new i1

/-- [lattice_vrf::ring::field::{lattice_vrf::ring::field::Accumulator}::finish]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Accumulator.finish
  (self : ring.field.Accumulator) : Result ring.field.Fq := do
  let i ← self >>> 48#i32
  let high ← lift (IScalar.cast .I64 i)
  let i1 ← lift (IScalar.cast .I64 self)
  let i2 ← 1#i64 <<< 48#i32
  let i3 ← i2 - 1#i64
  let low ← lift (i1 &&& i3)
  let c ← ring.field.Accumulator.finish.TWO_TO_48
  let f ← ring.field.Fq.Insts.CoreOpsArithMulConstantFq.mul high c
  ring.field.Fq.Insts.CoreOpsArithAddFqFq.add f low

/-- [lattice_vrf::ring::field::LANES]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.ring.field.LANES : Std.Usize := 4#usize

/-- [lattice_vrf::ring::field::{lattice_vrf::ring::field::Accumulator}::add_product]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Accumulator.add_product
  (self : ring.field.Accumulator) (a : ring.field.Fq) (b : ring.field.Fq) :
  Result ring.field.Accumulator
  := do
  let i ← lift (IScalar.cast .I128 a)
  let i1 ← lift (IScalar.cast .I128 b)
  let i2 ← i * i1
  let i3 ← self + i2
  ok i3

/-- [lattice_vrf::ring::field::{lattice_vrf::ring::field::Accumulator}::ZERO]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.ring.field.Accumulator.ZERO : ring.field.Accumulator := 0#i128

/-- [lattice_vrf::ring::field::{impl core::clone::Clone for lattice_vrf::ring::field::Accumulator}::clone]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Accumulator.Insts.CoreCloneClone.clone
  (self : ring.field.Accumulator) : Result ring.field.Accumulator := do
  ok self

/-- Trait implementation: [lattice_vrf::ring::field::{impl core::clone::Clone for lattice_vrf::ring::field::Accumulator}]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.field.Accumulator.Insts.CoreCloneClone : core.clone.Clone
  ring.field.Accumulator := {
  clone := ring.field.Accumulator.Insts.CoreCloneClone.clone
}

/-- [lattice_vrf::ring::field::{lattice_vrf::ring::field::Fq}::new]:
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
def _root_.lattice_vrf.ring.field.Fq.new (x : Std.I64) : Result ring.field.Fq := do
  ok x

/-- [lattice_vrf::ring::field::BACKEND]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.ring.field.BACKEND : Str := Rust.toStr "integer"

end lattice_vrf
