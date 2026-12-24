-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

/-- The calls that leave the translated code. -/
class Ext where
  /-- rotatable_vrf::hash::last -/
  hash_last : Array Std.U8 32#usize → Std.U32 → Result (Array Std.U128 2#usize)
  /-- rotatable_vrf::hash::weight -/
  hash_weight : Array Std.U8 32#usize → Std.Usize → Result Std.U128
  /-- rotatable_vrf::hash::third -/
  hash_third : Array Std.U8 32#usize → Slice Std.U128 → Result (Array Std.U8 32#usize)
  /-- rotatable_vrf::hash::tree -/
  hash_tree : Std.U128 → Std.Usize → Std.U128 → Result (Array Std.U128 2#usize)
  /-- rotatable_vrf::hash::second -/
  hash_second : Array Std.U8 32#usize → Slice Std.U128 → Slice Std.U128 → Result (Array Std.U8 32#usize)
  /-- rotatable_vrf::hash::line -/
  hash_line : Array Std.U8 32#usize → Std.Usize → Std.Usize → Result Std.U128
  /-- rotatable_vrf::hash::label -/
  hash_label : Std.U128 → Std.Usize → Slice Std.U64 → Std.Usize → Result (alloc.vec.Vec Std.U64)
  /-- rotatable_vrf::hash::leaf -/
  hash_leaf : Std.U128 → Std.Usize → Std.U128 → Std.Usize → Result ((Array Std.U8 32#usize) × (alloc.vec.Vec Std.U64))
  /-- rotatable_vrf::hash::seed_point -/
  hash_seed_point : Std.U128 → Result (Array Std.U64 5#usize)
  /-- rotatable_vrf::hash::first_of_key -/
  hash_first_of_key : Std.U128 → Array Std.U64 5#usize → vole.proof.First → Result (Array Std.U8 32#usize)
  /-- rotatable_vrf::hash::input -/
  hash_input : Slice Std.U8 → Result (Array Std.U64 5#usize)
  /-- rotatable_vrf::hash::first_of_lookup -/
  hash_first_of_lookup : Std.U128 → Array Std.U64 5#usize → Slice (Array (Array Std.U64 5#usize) 2#usize) → vole.proof.First → Result (Array Std.U8 32#usize)
  /-- rotatable_vrf::hash::alpha -/
  hash_alpha : Std.U128 → Array Std.U64 5#usize → Result (Array Std.U64 5#usize)
  /-- rotatable_vrf::hash::beta -/
  hash_beta : Std.U128 → Array Std.U64 5#usize → Result (Array Std.U64 5#usize)
  /-- rotatable_vrf::hash::first_of_shard -/
  hash_first_of_shard : Array Std.U128 2#usize → Array (Array Std.U64 5#usize) 2#usize → Array Std.U8 32#usize → Array Std.U8 32#usize → vole.proof.First → Result (Array Std.U8 32#usize)
  /-- rotatable_vrf::hash::inner -/
  hash_inner : Array Std.U8 32#usize → Slice Std.U128 → Result (Std.U128 × (Array Std.U8 32#usize))
  /-- rotatable_vrf::hash::circuit -/
  hash_circuit : Slice (Array Std.U32 4#usize) → Slice Std.U32 → Result (Array Std.U8 32#usize)
  /-- rotatable_vrf::hash::rows -/
  hash_rows : Slice (Array Std.U64 10#usize) → Result (Array Std.U8 32#usize)

variable [X : Ext]

def _root_.rotatable_vrf.hash.last := @X.hash_last

def _root_.rotatable_vrf.hash.weight := @X.hash_weight

def _root_.rotatable_vrf.hash.third := @X.hash_third

def _root_.rotatable_vrf.hash.tree := @X.hash_tree

def _root_.rotatable_vrf.hash.second := @X.hash_second

def _root_.rotatable_vrf.hash.line := @X.hash_line

def _root_.rotatable_vrf.hash.label := @X.hash_label

def _root_.rotatable_vrf.hash.leaf := @X.hash_leaf

def _root_.rotatable_vrf.hash.seed_point := @X.hash_seed_point

def _root_.rotatable_vrf.hash.first_of_key := @X.hash_first_of_key

def _root_.rotatable_vrf.hash.input := @X.hash_input

def _root_.rotatable_vrf.hash.first_of_lookup := @X.hash_first_of_lookup

def _root_.rotatable_vrf.hash.alpha := @X.hash_alpha

def _root_.rotatable_vrf.hash.beta := @X.hash_beta

def _root_.rotatable_vrf.hash.first_of_shard := @X.hash_first_of_shard

def _root_.rotatable_vrf.hash.inner := @X.hash_inner

def _root_.rotatable_vrf.hash.circuit := @X.hash_circuit

def _root_.rotatable_vrf.hash.rows := @X.hash_rows

end rotatable_vrf
