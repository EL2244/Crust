-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::error::{impl core::clone::Clone for ascon_vrf::error::Error}::clone]:
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
def _root_.ascon_vrf.error.Error.Insts.CoreCloneClone.clone
  (self : error.Error) : Result error.Error := do
  ok self

/-- Trait implementation: [ascon_vrf::error::{impl core::clone::Clone for ascon_vrf::error::Error}]
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
@[reducible]
def _root_.ascon_vrf.error.Error.Insts.CoreCloneClone : core.clone.Clone error.Error := {
  clone := error.Error.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::error::{impl core::marker::Copy for ascon_vrf::error::Error}]
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
@[reducible]
def _root_.ascon_vrf.error.Error.Insts.CoreMarkerCopy : core.marker.Copy error.Error := {
  cloneInst := error.Error.Insts.CoreCloneClone
}

/-- Trait implementation: [ascon_vrf::error::{impl core::marker::StructuralPartialEq for ascon_vrf::error::Error}]
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
@[reducible]
def _root_.ascon_vrf.error.Error.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq error.Error := {
}

/-- [ascon_vrf::error::{impl core::cmp::PartialEq<ascon_vrf::error::Error> for ascon_vrf::error::Error}::eq]:
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
def _root_.ascon_vrf.error.Error.Insts.CoreCmpPartialEqError.eq
  (self : error.Error) (other : error.Error) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | error.Error.Length __self_0 __self_1 =>
      match other with
      | error.Error.Length __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
      | error.Error.MalformedChallenge => ok true
      | error.Error.InvalidProof => ok true
    | error.Error.MalformedChallenge => ok true
    | error.Error.InvalidProof => ok true
  else ok false

/-- Trait implementation: [ascon_vrf::error::{impl core::cmp::PartialEq<ascon_vrf::error::Error> for ascon_vrf::error::Error}]
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
@[reducible]
def _root_.ascon_vrf.error.Error.Insts.CoreCmpPartialEqError : core.cmp.PartialEq error.Error
  error.Error := {
  eq := error.Error.Insts.CoreCmpPartialEqError.eq
}

/-- [ascon_vrf::error::{impl core::cmp::Eq for ascon_vrf::error::Error}::assert_fields_are_eq]:
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
def _root_.ascon_vrf.error.Error.Insts.CoreCmpEq.assert_fields_are_eq
  (self : error.Error) : Result Unit := do
  ok ()

/-- Trait implementation: [ascon_vrf::error::{impl core::cmp::Eq for ascon_vrf::error::Error}]
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
@[reducible]
def _root_.ascon_vrf.error.Error.Insts.CoreCmpEq : core.cmp.Eq error.Error := {
  partialEqInst := error.Error.Insts.CoreCmpPartialEqError
  assert_fields_are_eq := error.Error.Insts.CoreCmpEq.assert_fields_are_eq
}

end ascon_vrf
