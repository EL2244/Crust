-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

/-- The calls that leave the translated code. -/
class Ext where
  /-- table_vrf::hash::parent -/
  hash_parent : node.Node Std.U32 → node.Node Std.U32 → Result (node.Node Std.U32)
  /-- table_vrf::hash::step -/
  hash_step : node.Node Std.U32 → Result (node.Node Std.U32)
  /-- table_vrf::hash::chain_end_lanes -/
  hash_chain_end_lanes : node.Node Std.U32 → node.Lanes → Result (node.Node node.Lanes)
  /-- table_vrf::hash::step_lanes -/
  hash_step_lanes : node.Node node.Lanes → Result (node.Node node.Lanes)
  /-- table_vrf::hash::chain_end -/
  hash_chain_end : node.Node Std.U32 → Std.U32 → Result (node.Node Std.U32)
  /-- table_vrf::hash::chain_output -/
  hash_chain_output : node.Node Std.U32 → Std.U32 → Std.U32 → node.Node Std.U32 → Slice Std.U8 → Result (node.Node Std.U32)
  /-- table_vrf::hash::salt -/
  hash_salt : node.Node Std.U32 → Result (Array Std.U32 4#usize)
  /-- table_vrf::hash::table_secret -/
  hash_table_secret : node.Node Std.U32 → Std.U32 → Result (Array Std.U32 4#usize)
  /-- table_vrf::hash::table_secret_lanes -/
  hash_table_secret_lanes : node.Node Std.U32 → node.Lanes → Result (Array node.Lanes 4#usize)
  /-- table_vrf::hash::leaf -/
  hash_leaf : Array Std.U32 4#usize → Std.U32 → Array Std.U32 4#usize → Result (node.Node Std.U32)
  /-- table_vrf::hash::leaf_lanes -/
  hash_leaf_lanes : Array Std.U32 4#usize → node.Lanes → Array node.Lanes 4#usize → Result (node.Node node.Lanes)
  /-- table_vrf::hash::parent_lanes -/
  hash_parent_lanes : node.Node node.Lanes → node.Node node.Lanes → Result (node.Node node.Lanes)
  /-- table_vrf::hash::table_output -/
  hash_table_output : Array Std.U32 4#usize → node.Node Std.U32 → Std.U32 → Array Std.U32 4#usize → Slice Std.U8 → Result (node.Node Std.U32)
  /-- table_vrf::hash::draws -/
  hash_draws : node.Node Std.U32 → node.Node Std.U32 → Std.U32 → Std.U32 → node.Node Std.U32 → Result (sha256.Sha256 Std.U32)
  /-- table_vrf::hash::draws_lanes -/
  hash_draws_lanes : node.Node Std.U32 → node.Node Std.U32 → Std.U32 → node.Lanes → node.Node node.Lanes → Result (sha256.Sha256 node.Lanes)
  /-- table_vrf::hash::gap_draw -/
  hash_gap_draw : sha256.Sha256 Std.U32 → Std.U32 → node.Node Std.U32 → Result (node.Node Std.U32)
  /-- table_vrf::hash::gap_draw_lanes -/
  hash_gap_draw_lanes : sha256.Sha256 node.Lanes → node.Lanes → node.Node node.Lanes → Result (node.Node node.Lanes)
  /-- table_vrf::hash::value_draw -/
  hash_value_draw : sha256.Sha256 Std.U32 → Std.U32 → node.Node Std.U32 → Result (node.Node Std.U32)

variable [X : Ext]

def _root_.table_vrf.hash.parent := @X.hash_parent

def _root_.table_vrf.hash.step := @X.hash_step

def _root_.table_vrf.hash.chain_end_lanes := @X.hash_chain_end_lanes

def _root_.table_vrf.hash.step_lanes := @X.hash_step_lanes

def _root_.table_vrf.hash.chain_end := @X.hash_chain_end

def _root_.table_vrf.hash.chain_output := @X.hash_chain_output

def _root_.table_vrf.hash.salt := @X.hash_salt

def _root_.table_vrf.hash.table_secret := @X.hash_table_secret

def _root_.table_vrf.hash.table_secret_lanes := @X.hash_table_secret_lanes

def _root_.table_vrf.hash.leaf := @X.hash_leaf

def _root_.table_vrf.hash.leaf_lanes := @X.hash_leaf_lanes

def _root_.table_vrf.hash.parent_lanes := @X.hash_parent_lanes

def _root_.table_vrf.hash.table_output := @X.hash_table_output

def _root_.table_vrf.hash.draws := @X.hash_draws

def _root_.table_vrf.hash.draws_lanes := @X.hash_draws_lanes

def _root_.table_vrf.hash.gap_draw := @X.hash_gap_draw

def _root_.table_vrf.hash.gap_draw_lanes := @X.hash_gap_draw_lanes

def _root_.table_vrf.hash.value_draw := @X.hash_value_draw

end table_vrf
