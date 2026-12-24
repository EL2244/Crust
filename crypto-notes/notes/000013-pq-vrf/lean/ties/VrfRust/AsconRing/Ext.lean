-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

/-- The calls that leave the translated code. -/
class Ext where
  /-- ascon_ring_vrf::oracle::input_point -/
  oracle_input_point : Slice Std.U8 → Result (Array Std.U64 5#usize)
  /-- ascon_ring_vrf::oracle::key_point -/
  oracle_key_point : Result (Array Std.U64 5#usize)
  /-- ascon_ring_vrf::oracle::constraint_weights -/
  oracle_constraint_weights : params.Suite → Array Std.U64 4#usize → Result (alloc.vec.Vec primitives.field.Gf128)
  /-- ascon_ring_vrf::oracle::output -/
  oracle_output : Slice Std.U8 → Array Std.U64 5#usize → Result (Array Std.U8 32#usize)
  /-- ascon_ring_vrf::oracle::leaves -/
  oracle_leaves : params.Suite → Array Std.U64 4#usize → Array Std.U64 8#usize → Array Std.U128 8#usize → Result (Array voleith.tree.Leaf 8#usize)
  /-- ascon_ring_vrf::oracle::nodes -/
  oracle_nodes : params.Suite → Array Std.U64 4#usize → Array Std.U64 8#usize → Array Std.U128 8#usize → Result (Array (Array Std.U128 2#usize) 8#usize)
  /-- ascon_ring_vrf::oracle::labels -/
  oracle_labels : Array Std.U64 4#usize → Slice (primitives.bits.Bits 19#usize) → Result (Array Std.U64 312#usize)
  /-- ascon_ring_vrf::oracle::grinding -/
  oracle_grinding : Array Std.U64 4#usize → Std.U64 → Result ((Array Std.U128 8#usize) × (Array Std.U64 8#usize))
  /-- ascon_ring_vrf::oracle::third_message -/
  oracle_third_message : Array Std.U64 4#usize → Array primitives.field.Gf128 8#usize → primitives.field.Gf128 → Result (Array Std.U64 4#usize)
  /-- ascon_ring_vrf::oracle::second_message -/
  oracle_second_message : Array Std.U64 4#usize → Array primitives.field.Gf128 4#usize → Array primitives.field.Gf128 4#usize → Result (Array Std.U64 4#usize)
  /-- ascon_ring_vrf::oracle::line_matrix -/
  oracle_line_matrix : params.Suite → Array Std.U64 4#usize → Result (alloc.vec.Vec primitives.field.Gf128)
  /-- ascon_ring_vrf::oracle::first_message -/
  oracle_first_message : Array Std.U64 4#usize → Slice (Array Std.U64 4#usize) → Array Std.U8 2112#usize → Result (Array Std.U64 4#usize)
  /-- ascon_ring_vrf::oracle::statement -/
  oracle_statement : proof.Statement → Array Std.U64 5#usize → Std.U128 → Result (Array Std.U64 4#usize)
  /-- ascon_ring_vrf::oracle::ring -/
  oracle_ring : Slice keys.PublicKey → Result (Array Std.U64 4#usize)

variable [X : Ext]

def _root_.ascon_ring_vrf.oracle.input_point := @X.oracle_input_point

def _root_.ascon_ring_vrf.oracle.key_point := @X.oracle_key_point

def _root_.ascon_ring_vrf.oracle.constraint_weights := @X.oracle_constraint_weights

def _root_.ascon_ring_vrf.oracle.output := @X.oracle_output

def _root_.ascon_ring_vrf.oracle.leaves := @X.oracle_leaves

def _root_.ascon_ring_vrf.oracle.nodes := @X.oracle_nodes

def _root_.ascon_ring_vrf.oracle.labels := @X.oracle_labels

def _root_.ascon_ring_vrf.oracle.grinding := @X.oracle_grinding

def _root_.ascon_ring_vrf.oracle.third_message := @X.oracle_third_message

def _root_.ascon_ring_vrf.oracle.second_message := @X.oracle_second_message

def _root_.ascon_ring_vrf.oracle.line_matrix := @X.oracle_line_matrix

def _root_.ascon_ring_vrf.oracle.first_message := @X.oracle_first_message

def _root_.ascon_ring_vrf.oracle.statement := @X.oracle_statement

def _root_.ascon_ring_vrf.oracle.ring := @X.oracle_ring

end ascon_ring_vrf
