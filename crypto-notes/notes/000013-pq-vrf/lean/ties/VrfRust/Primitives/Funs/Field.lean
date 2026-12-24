-- Written by lean/ties/translate.py from the crate vrf-primitives. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Primitives.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace vrf_primitives

/-- [vrf_primitives::field::COMB]
    Source: 'code/primitives/src/field.rs' -/
@[global_simps, irreducible]
def _root_.vrf_primitives.field.COMB : Std.U128 := 43907402183346898511403175152486220833#u128

/-- [vrf_primitives::field::teeth]:
    Source: 'code/primitives/src/field.rs' -/
def _root_.vrf_primitives.field.teeth (x : Std.U64) (i : Std.U32) : Result Std.U128 := do
  let i1 ← lift (UScalar.cast .U64 field.COMB)
  let i2 ← i1 <<< i
  let i3 ← lift (x &&& i2)
  ok (UScalar.cast .U128 i3)

/-- [vrf_primitives::field::clmul]:
    Source: 'code/primitives/src/field.rs' -/
def _root_.vrf_primitives.field.clmul (a : Std.U64) (b : Std.U64) : Result Std.U128 := do
  let a0 ← field.teeth a 0#u32
  let a1 ← field.teeth a 1#u32
  let a2 ← field.teeth a 2#u32
  let a3 ← field.teeth a 3#u32
  let a4 ← field.teeth a 4#u32
  let b0 ← field.teeth b 0#u32
  let b1 ← field.teeth b 1#u32
  let b2 ← field.teeth b 2#u32
  let b3 ← field.teeth b 3#u32
  let b4 ← field.teeth b 4#u32
  let i ← a0 * b0
  let i1 ← a1 * b4
  let i2 ← lift (i ^^^ i1)
  let i3 ← a2 * b3
  let i4 ← lift (i2 ^^^ i3)
  let i5 ← a3 * b2
  let i6 ← lift (i4 ^^^ i5)
  let i7 ← a4 * b1
  let z0 ← lift (i6 ^^^ i7)
  let i8 ← a0 * b1
  let i9 ← a1 * b0
  let i10 ← lift (i8 ^^^ i9)
  let i11 ← a2 * b4
  let i12 ← lift (i10 ^^^ i11)
  let i13 ← a3 * b3
  let i14 ← lift (i12 ^^^ i13)
  let i15 ← a4 * b2
  let z1 ← lift (i14 ^^^ i15)
  let i16 ← a0 * b2
  let i17 ← a1 * b1
  let i18 ← lift (i16 ^^^ i17)
  let i19 ← a2 * b0
  let i20 ← lift (i18 ^^^ i19)
  let i21 ← a3 * b4
  let i22 ← lift (i20 ^^^ i21)
  let i23 ← a4 * b3
  let z2 ← lift (i22 ^^^ i23)
  let i24 ← a0 * b3
  let i25 ← a1 * b2
  let i26 ← lift (i24 ^^^ i25)
  let i27 ← a2 * b1
  let i28 ← lift (i26 ^^^ i27)
  let i29 ← a3 * b0
  let i30 ← lift (i28 ^^^ i29)
  let i31 ← a4 * b4
  let z3 ← lift (i30 ^^^ i31)
  let i32 ← a0 * b4
  let i33 ← a1 * b3
  let i34 ← lift (i32 ^^^ i33)
  let i35 ← a2 * b2
  let i36 ← lift (i34 ^^^ i35)
  let i37 ← a3 * b1
  let i38 ← lift (i36 ^^^ i37)
  let i39 ← a4 * b0
  let z4 ← lift (i38 ^^^ i39)
  let i40 ← lift (z0 &&& field.COMB)
  let i41 ← field.COMB <<< 1#i32
  let i42 ← lift (z1 &&& i41)
  let i43 ← lift (i40 ^^^ i42)
  let i44 ← field.COMB <<< 2#i32
  let i45 ← lift (z2 &&& i44)
  let i46 ← lift (i43 ^^^ i45)
  let i47 ← field.COMB <<< 3#i32
  let i48 ← lift (z3 &&& i47)
  let i49 ← lift (i46 ^^^ i48)
  let i50 ← field.COMB <<< 4#i32
  let i51 ← lift (z4 &&& i50)
  ok (i49 ^^^ i51)

/-- [vrf_primitives::field::times_x64]:
    Source: 'code/primitives/src/field.rs' -/
def _root_.vrf_primitives.field.times_x64 (x : Std.U128) : Result Std.U128 := do
  let high ← x >>> 64#i32
  let i ← x <<< 64#i32
  let i1 ← lift (i ^^^ high)
  let i2 ← high <<< 1#i32
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← high <<< 2#i32
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← high <<< 7#i32
  ok (i5 ^^^ i6)

/-- [vrf_primitives::field::{impl core::clone::Clone for vrf_primitives::field::Unreduced}::clone]:
    Source: 'code/primitives/src/field.rs' -/
def _root_.vrf_primitives.field.Unreduced.Insts.CoreCloneClone.clone
  (self : field.Unreduced) : Result field.Unreduced := do
  ok self

/-- Trait implementation: [vrf_primitives::field::{impl core::clone::Clone for vrf_primitives::field::Unreduced}]
    Source: 'code/primitives/src/field.rs' -/
@[reducible]
def _root_.vrf_primitives.field.Unreduced.Insts.CoreCloneClone : core.clone.Clone field.Unreduced
  := {
  clone := field.Unreduced.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [vrf_primitives::field::{impl core::marker::Copy for vrf_primitives::field::Unreduced}]
    Source: 'code/primitives/src/field.rs' -/
@[reducible]
def _root_.vrf_primitives.field.Unreduced.Insts.CoreMarkerCopy : core.marker.Copy field.Unreduced
  := {
  cloneInst := field.Unreduced.Insts.CoreCloneClone
}

/-- [vrf_primitives::field::{vrf_primitives::field::Unreduced}::zero]:
    Source: 'code/primitives/src/field.rs' -/
def _root_.vrf_primitives.field.Unreduced.zero : Result field.Unreduced := do
  ok { low := 0#u128, middle := 0#u128, high := 0#u128 }

/-- [vrf_primitives::field::{vrf_primitives::field::Unreduced}::add_product]:
    Source: 'code/primitives/src/field.rs' -/
def _root_.vrf_primitives.field.Unreduced.add_product
  (self : field.Unreduced) (a : Std.U128) (b : Std.U128) :
  Result field.Unreduced
  := do
  let a0 ← lift (UScalar.cast .U64 a)
  let i ← a >>> 64#i32
  let a1 ← lift (UScalar.cast .U64 i)
  let b0 ← lift (UScalar.cast .U64 b)
  let i1 ← b >>> 64#i32
  let b1 ← lift (UScalar.cast .U64 i1)
  let i2 ← field.clmul a0 b0
  let i3 ← lift (self.low ^^^ i2)
  let i4 ← field.clmul a0 b1
  let i5 ← field.clmul a1 b0
  let i6 ← lift (i4 ^^^ i5)
  let i7 ← lift (self.middle ^^^ i6)
  let i8 ← field.clmul a1 b1
  let i9 ← lift (self.high ^^^ i8)
  ok { low := i3, middle := i7, high := i9 }

/-- [vrf_primitives::field::{vrf_primitives::field::Unreduced}::reduce]:
    Source: 'code/primitives/src/field.rs' -/
def _root_.vrf_primitives.field.Unreduced.reduce (self : field.Unreduced) : Result Std.U128 := do
  let i ← field.times_x64 self.high
  let i1 ← lift (self.middle ^^^ i)
  let i2 ← field.times_x64 i1
  ok (self.low ^^^ i2)

/-- [vrf_primitives::field::mul]:
    Source: 'code/primitives/src/field.rs' -/
def _root_.vrf_primitives.field.mul (a : Std.U128) (b : Std.U128) : Result Std.U128 := do
  let product ← field.Unreduced.zero
  let product1 ← field.Unreduced.add_product product a b
  field.Unreduced.reduce product1

end vrf_primitives
