-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::error::{impl core::clone::Clone for lattice_vrf::error::Error}::clone]:
    Source: 'designs/d-lattice/rust/src/error.rs' -/
def _root_.lattice_vrf.error.Error.Insts.CoreCloneClone.clone
  (self : error.Error) : Result error.Error := do
  ok self

/-- Trait implementation: [lattice_vrf::error::{impl core::clone::Clone for lattice_vrf::error::Error}]
    Source: 'designs/d-lattice/rust/src/error.rs' -/
@[reducible]
def _root_.lattice_vrf.error.Error.Insts.CoreCloneClone : core.clone.Clone error.Error := {
  clone := error.Error.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [lattice_vrf::error::{impl core::marker::Copy for lattice_vrf::error::Error}]
    Source: 'designs/d-lattice/rust/src/error.rs' -/
@[reducible]
def _root_.lattice_vrf.error.Error.Insts.CoreMarkerCopy : core.marker.Copy error.Error := {
  cloneInst := error.Error.Insts.CoreCloneClone
}

/-- Trait implementation: [lattice_vrf::error::{impl core::marker::StructuralPartialEq for lattice_vrf::error::Error}]
    Source: 'designs/d-lattice/rust/src/error.rs' -/
@[reducible]
def _root_.lattice_vrf.error.Error.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq error.Error := {
}

/-- [lattice_vrf::error::{impl core::cmp::PartialEq<lattice_vrf::error::Error> for lattice_vrf::error::Error}::eq]:
    Source: 'designs/d-lattice/rust/src/error.rs' -/
def _root_.lattice_vrf.error.Error.Insts.CoreCmpPartialEqError.eq
  (self : error.Error) (other : error.Error) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [lattice_vrf::error::{impl core::cmp::PartialEq<lattice_vrf::error::Error> for lattice_vrf::error::Error}]
    Source: 'designs/d-lattice/rust/src/error.rs' -/
@[reducible]
impl_def error.Error.Insts.CoreCmpPartialEqError : core.cmp.PartialEq
  error.Error error.Error := {
  eq := error.Error.Insts.CoreCmpPartialEqError.eq
  ne := core.cmp.PartialEq.ne.trait_default
    error.Error.Insts.CoreCmpPartialEqError
}

/-- [lattice_vrf::error::{impl core::cmp::Eq for lattice_vrf::error::Error}::assert_fields_are_eq]:
    Source: 'designs/d-lattice/rust/src/error.rs' -/
def _root_.lattice_vrf.error.Error.Insts.CoreCmpEq.assert_fields_are_eq
  (self : error.Error) : Result Unit := do
  ok ()

/-- Trait implementation: [lattice_vrf::error::{impl core::cmp::Eq for lattice_vrf::error::Error}]
    Source: 'designs/d-lattice/rust/src/error.rs' -/
@[reducible]
def _root_.lattice_vrf.error.Error.Insts.CoreCmpEq : core.cmp.Eq error.Error := {
  partialEqInst := error.Error.Insts.CoreCmpPartialEqError
  assert_fields_are_eq := error.Error.Insts.CoreCmpEq.assert_fields_are_eq
}

end lattice_vrf
