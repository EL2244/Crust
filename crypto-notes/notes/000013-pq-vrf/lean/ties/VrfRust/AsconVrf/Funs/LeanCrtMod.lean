-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.LeanCrtTables
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::crt::PRODUCTS]
    Source: 'designs/d-symmetric/rust/src/lean/crt/mod.rs' -/
@[global_simps, irreducible] def _root_.ascon_vrf.lean.crt.PRODUCTS : Std.Usize := 312#usize

/-- [ascon_vrf::lean::crt::lifts]:
    Source: 'designs/d-symmetric/rust/src/lean/crt/mod.rs' -/
def _root_.ascon_vrf.lean.crt.lifts
  (params : lean.params.Params) : Result (alloc.vec.Vec Std.U128) := do
  match params with
  | lean.params.Params.Recommended =>
    let s ← lift (Array.to_slice lean.crt.tables.RECOMMENDED_LIFT)
    alloc.slice.Slice.to_vec core.clone.CloneU128 s
  | lean.params.Params.Fast =>
    let s ← lift (Array.to_slice lean.crt.tables.FAST_LIFT)
    alloc.slice.Slice.to_vec core.clone.CloneU128 s
  | lean.params.Params.Slow =>
    let s ← lift (Array.to_slice lean.crt.tables.SLOW_LIFT)
    alloc.slice.Slice.to_vec core.clone.CloneU128 s

/-- [ascon_vrf::lean::crt::modulus]:
    Source: 'designs/d-symmetric/rust/src/lean/crt/mod.rs' -/
def _root_.ascon_vrf.lean.crt.modulus (params : lean.params.Params) : Result Std.U128 := do
  match params with
  | lean.params.Params.Recommended => ok lean.crt.tables.RECOMMENDED_MODULUS
  | lean.params.Params.Fast => ok lean.crt.tables.FAST_MODULUS
  | lean.params.Params.Slow => ok lean.crt.tables.SLOW_MODULUS

/-- [ascon_vrf::lean::crt::tree_weights]:
    Source: 'designs/d-symmetric/rust/src/lean/crt/mod.rs' -/
def _root_.ascon_vrf.lean.crt.tree_weights
  (params : lean.params.Params) : Result (alloc.vec.Vec Std.U128) := do
  match params with
  | lean.params.Params.Recommended =>
    let s ← lift (Array.to_slice lean.crt.tables.RECOMMENDED_TREE_WEIGHTS)
    alloc.slice.Slice.to_vec core.clone.CloneU128 s
  | lean.params.Params.Fast =>
    let s ← lift (Array.to_slice lean.crt.tables.FAST_TREE_WEIGHTS)
    alloc.slice.Slice.to_vec core.clone.CloneU128 s
  | lean.params.Params.Slow =>
    let s ← lift (Array.to_slice lean.crt.tables.SLOW_TREE_WEIGHTS)
    alloc.slice.Slice.to_vec core.clone.CloneU128 s

/-- [ascon_vrf::lean::crt::challenge_forms]:
    Source: 'designs/d-symmetric/rust/src/lean/crt/mod.rs' -/
def _root_.ascon_vrf.lean.crt.challenge_forms
  (params : lean.params.Params) : Result (Array Std.U128 312#usize) := do
  match params with
  | lean.params.Params.Recommended =>
    ok lean.crt.tables.RECOMMENDED_CHALLENGE_FORMS
  | lean.params.Params.Fast => ok lean.crt.tables.FAST_CHALLENGE_FORMS
  | lean.params.Params.Slow => ok lean.crt.tables.SLOW_CHALLENGE_FORMS

/-- [ascon_vrf::lean::crt::product_weights]:
    Source: 'designs/d-symmetric/rust/src/lean/crt/mod.rs' -/
def _root_.ascon_vrf.lean.crt.product_weights
  (params : lean.params.Params) : Result (Array Std.U128 312#usize) := do
  match params with
  | lean.params.Params.Recommended =>
    ok lean.crt.tables.RECOMMENDED_PRODUCT_WEIGHTS
  | lean.params.Params.Fast => ok lean.crt.tables.FAST_PRODUCT_WEIGHTS
  | lean.params.Params.Slow => ok lean.crt.tables.SLOW_PRODUCT_WEIGHTS

end ascon_vrf
