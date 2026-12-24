-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::arch::poly::{impl core::clone::Clone for rotatable_vrf::arch::poly::Gf128}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.Insts.CoreCloneClone.clone
  (self : arch.poly.Gf128) : Result arch.poly.Gf128 := do
  ok self

/-- Trait implementation: [rotatable_vrf::arch::poly::{impl core::clone::Clone for rotatable_vrf::arch::poly::Gf128}]
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.poly.Gf128.Insts.CoreCloneClone : core.clone.Clone arch.poly.Gf128
  := {
  clone := arch.poly.Gf128.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rotatable_vrf::arch::poly::{impl core::marker::Copy for rotatable_vrf::arch::poly::Gf128}]
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.poly.Gf128.Insts.CoreMarkerCopy : core.marker.Copy arch.poly.Gf128
  := {
  cloneInst := arch.poly.Gf128.Insts.CoreCloneClone
}

/-- [rotatable_vrf::arch::poly::{rotatable_vrf::arch::poly::Gf128}::new]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.new (bits1 : Std.U128) : Result arch.poly.Gf128 := do
  ok bits1

/-- [rotatable_vrf::arch::poly::{rotatable_vrf::arch::poly::Gf128}::bits]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.bits (self : arch.poly.Gf128) : Result Std.U128 := do
  ok self

/-- [rotatable_vrf::arch::poly::{rotatable_vrf::arch::poly::Gf128}::add]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.add
  (self : arch.poly.Gf128) (other : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  let i ← lift (self ^^^ other)
  ok i

/-- [rotatable_vrf::arch::poly::{rotatable_vrf::arch::poly::Gf128}::mul]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Gf128.mul
  (self : arch.poly.Gf128) (other : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  let i ← vrf_primitives.field.mul self other
  ok i

/-- [rotatable_vrf::arch::poly::{impl core::clone::Clone for rotatable_vrf::arch::poly::Unreduced}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Unreduced.Insts.CoreCloneClone.clone
  (self : arch.poly.Unreduced) : Result arch.poly.Unreduced := do
  ok self

/-- Trait implementation: [rotatable_vrf::arch::poly::{impl core::clone::Clone for rotatable_vrf::arch::poly::Unreduced}]
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
@[reducible]
def _root_.rotatable_vrf.arch.poly.Unreduced.Insts.CoreCloneClone : core.clone.Clone
  arch.poly.Unreduced := {
  clone := arch.poly.Unreduced.Insts.CoreCloneClone.clone
}

/-- [rotatable_vrf::arch::poly::{rotatable_vrf::arch::poly::Unreduced}::zero]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Unreduced.zero : Result arch.poly.Unreduced := do
  let u ← vrf_primitives.field.Unreduced.zero
  ok u

/-- [rotatable_vrf::arch::poly::{rotatable_vrf::arch::poly::Unreduced}::add_product]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Unreduced.add_product
  (self : arch.poly.Unreduced) (a : arch.poly.Gf128) (b : arch.poly.Gf128) :
  Result arch.poly.Unreduced
  := do
  let u ← vrf_primitives.field.Unreduced.add_product self a b
  ok u

/-- [rotatable_vrf::arch::poly::{rotatable_vrf::arch::poly::Unreduced}::reduce]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.Unreduced.reduce
  (self : arch.poly.Unreduced) : Result arch.poly.Gf128 := do
  let i ← vrf_primitives.field.Unreduced.reduce self
  ok i

/-- [rotatable_vrf::arch::poly::clmul]:
    Source: 'designs/d-sys-transparency/rust/src/arch/poly.rs' -/
def _root_.rotatable_vrf.arch.poly.clmul (a : Std.U64) (b : Std.U64) : Result Std.U128 := do
  vrf_primitives.field.clmul a b

end rotatable_vrf
