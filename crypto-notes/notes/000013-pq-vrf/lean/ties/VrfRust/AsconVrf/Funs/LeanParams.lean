-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.PrimitivesBits
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Params}::challenge_bits]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.challenge_bits
  (self : lean.params.Params) : Result Std.Usize := do
  match self with
  | lean.params.Params.Recommended => ok 112#usize
  | lean.params.Params.Fast => ok 117#usize
  | lean.params.Params.Slow => ok 109#usize

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Params}::tree_count]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.tree_count
  (self : lean.params.Params) : Result Std.Usize := do
  match self with
  | lean.params.Params.Recommended => ok 9#usize
  | lean.params.Params.Fast => ok 14#usize
  | lean.params.Params.Slow => ok 7#usize

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Params}::tree]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.tree
  (self : lean.params.Params) (index : Std.Usize) :
  Result lean.params.TreeShape
  := do
  let count ← lean.params.Params.tree_count self
  let bits ← lean.params.Params.challenge_bits self
  let depth ← bits / count
  let deeper ← bits % count
  if index < deeper
  then
    let i ← depth + 1#usize
    let i1 ← depth + 1#usize
    let i2 ← index * i1
    ok { index, depth := i, first_bit := i2 }
  else
    let i ← index * depth
    let i1 ← i + deeper
    ok { index, depth, first_bit := i1 }

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Challenge}::bits]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Challenge.bits
  (self : lean.params.Challenge) : Result Std.U128 := do
  ok self

/-- [ascon_vrf::lean::params::{impl core::clone::Clone for ascon_vrf::lean::params::Params}::clone]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.Insts.CoreCloneClone.clone
  (self : lean.params.Params) : Result lean.params.Params := do
  ok self

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::clone::Clone for ascon_vrf::lean::params::Params}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Params.Insts.CoreCloneClone : core.clone.Clone
  lean.params.Params := {
  clone := lean.params.Params.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::marker::Copy for ascon_vrf::lean::params::Params}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Params.Insts.CoreMarkerCopy : core.marker.Copy
  lean.params.Params := {
  cloneInst := lean.params.Params.Insts.CoreCloneClone
}

/-- [ascon_vrf::lean::params::{impl core::default::Default for ascon_vrf::lean::params::Params}::default]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.Insts.CoreDefaultDefault.default
  : Result lean.params.Params := do
  ok lean.params.Params.Recommended

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::default::Default for ascon_vrf::lean::params::Params}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Params.Insts.CoreDefaultDefault : core.default.Default
  lean.params.Params := {
  default := lean.params.Params.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::marker::StructuralPartialEq for ascon_vrf::lean::params::Params}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Params.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq lean.params.Params := {
}

/-- [ascon_vrf::lean::params::{impl core::cmp::PartialEq<ascon_vrf::lean::params::Params> for ascon_vrf::lean::params::Params}::eq]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.Insts.CoreCmpPartialEqParams.eq
  (self : lean.params.Params) (other : lean.params.Params) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::cmp::PartialEq<ascon_vrf::lean::params::Params> for ascon_vrf::lean::params::Params}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Params.Insts.CoreCmpPartialEqParams : core.cmp.PartialEq
  lean.params.Params lean.params.Params := {
  eq := lean.params.Params.Insts.CoreCmpPartialEqParams.eq
}

/-- [ascon_vrf::lean::params::{impl core::cmp::Eq for ascon_vrf::lean::params::Params}::assert_fields_are_eq]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.Insts.CoreCmpEq.assert_fields_are_eq
  (self : lean.params.Params) : Result Unit := do
  ok ()

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::cmp::Eq for ascon_vrf::lean::params::Params}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Params.Insts.CoreCmpEq : core.cmp.Eq lean.params.Params := {
  partialEqInst := lean.params.Params.Insts.CoreCmpPartialEqParams
  assert_fields_are_eq :=
    lean.params.Params.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Params}::ALL]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.params.Params.ALL : Array lean.params.Params 3#usize :=
  Array.make 3#usize [
    lean.params.Params.Recommended, lean.params.Params.Fast,
    lean.params.Params.Slow
    ]

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Params}::MAX_TREES]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.params.Params.MAX_TREES : Std.Usize := 20#usize

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Params}::challenge_bytes]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.challenge_bytes
  (self : lean.params.Params) : Result Std.Usize := do
  let i ← lean.params.Params.challenge_bits self
  core.num.Usize.div_ceil i 8#usize

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Params}::commitment_bytes]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Params.commitment_bytes
  (self : lean.params.Params) : Result Std.Usize := do
  match self with
  | lean.params.Params.Recommended => ok 17#usize
  | lean.params.Params.Fast => ok 19#usize
  | lean.params.Params.Slow => ok 17#usize

/-- [ascon_vrf::lean::params::{impl core::clone::Clone for ascon_vrf::lean::params::TreeShape}::clone]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.TreeShape.Insts.CoreCloneClone.clone
  (self : lean.params.TreeShape) : Result lean.params.TreeShape := do
  ok self

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::clone::Clone for ascon_vrf::lean::params::TreeShape}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.TreeShape.Insts.CoreCloneClone : core.clone.Clone
  lean.params.TreeShape := {
  clone := lean.params.TreeShape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::marker::Copy for ascon_vrf::lean::params::TreeShape}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.TreeShape.Insts.CoreMarkerCopy : core.marker.Copy
  lean.params.TreeShape := {
  cloneInst := lean.params.TreeShape.Insts.CoreCloneClone
}

/-- [ascon_vrf::lean::params::{impl core::clone::Clone for ascon_vrf::lean::params::Challenge}::clone]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Challenge.Insts.CoreCloneClone.clone
  (self : lean.params.Challenge) : Result lean.params.Challenge := do
  ok self

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::clone::Clone for ascon_vrf::lean::params::Challenge}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Challenge.Insts.CoreCloneClone : core.clone.Clone
  lean.params.Challenge := {
  clone := lean.params.Challenge.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::lean::params::{impl core::marker::Copy for ascon_vrf::lean::params::Challenge}]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Challenge.Insts.CoreMarkerCopy : core.marker.Copy
  lean.params.Challenge := {
  cloneInst := lean.params.Challenge.Insts.CoreCloneClone
}

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Challenge}::new]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Challenge.new
  (params : lean.params.Params) (bits : Std.U128) :
  Result (Option lean.params.Challenge)
  := do
  if bits != 0#u128
  then
    let i ← lean.params.Params.challenge_bits params
    let i1 ← bits >>> i
    if i1 = 0#u128
    then ok (some bits)
    else ok none
  else ok none

/-- [ascon_vrf::lean::params::{ascon_vrf::lean::params::Challenge}::hidden_leaf]:
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
def _root_.ascon_vrf.lean.params.Challenge.hidden_leaf
  (self : lean.params.Challenge) (tree : lean.params.TreeShape) :
  Result Std.Usize
  := do
  let i ← self >>> tree.first_bit
  let i1 ← primitives.bits.truncate i tree.depth
  ok (UScalar.cast .Usize i1)

end ascon_vrf
