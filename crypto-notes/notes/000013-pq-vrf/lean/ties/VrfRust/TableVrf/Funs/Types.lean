-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import VrfRust.TableVrf.Funs.Node
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::types::SLOTS]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.types.SLOTS : Result Std.U32 := 1#u32 <<< 20#i32

/-- [table_vrf::types::{impl core::clone::Clone for table_vrf::types::Output}::clone]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Output.Insts.CoreCloneClone.clone
  (self : types.Output) : Result types.Output := do
  ok self

/-- [table_vrf::types::{impl core::clone::Clone for table_vrf::types::Slot}::clone]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Slot.Insts.CoreCloneClone.clone
  (self : types.Slot) : Result types.Slot := do
  ok self

/-- Trait implementation: [table_vrf::types::{impl core::clone::Clone for table_vrf::types::Slot}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Slot.Insts.CoreCloneClone : core.clone.Clone types.Slot := {
  clone := types.Slot.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::types::{impl core::marker::Copy for table_vrf::types::Slot}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Slot.Insts.CoreMarkerCopy : core.marker.Copy types.Slot := {
  cloneInst := types.Slot.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::types::{impl core::marker::StructuralPartialEq for table_vrf::types::Slot}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Slot.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq types.Slot := {
}

/-- [table_vrf::types::{impl core::cmp::PartialEq<table_vrf::types::Slot> for table_vrf::types::Slot}::eq]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Slot.Insts.CoreCmpPartialEqSlot.eq
  (self : types.Slot) (other : types.Slot) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [table_vrf::types::{impl core::cmp::PartialEq<table_vrf::types::Slot> for table_vrf::types::Slot}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
impl_def types.Slot.Insts.CoreCmpPartialEqSlot : core.cmp.PartialEq types.Slot
  types.Slot := {
  eq := types.Slot.Insts.CoreCmpPartialEqSlot.eq
  ne := core.cmp.PartialEq.ne.trait_default
    types.Slot.Insts.CoreCmpPartialEqSlot
}

/-- [table_vrf::types::{impl core::cmp::Eq for table_vrf::types::Slot}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Slot.Insts.CoreCmpEq.assert_fields_are_eq
  (self : types.Slot) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::types::{impl core::cmp::Eq for table_vrf::types::Slot}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Slot.Insts.CoreCmpEq : core.cmp.Eq types.Slot := {
  partialEqInst := types.Slot.Insts.CoreCmpPartialEqSlot
  assert_fields_are_eq := types.Slot.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::types::{impl core::cmp::Ord for table_vrf::types::Slot}::cmp]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Slot.Insts.CoreCmpOrd.cmp
  (self : types.Slot) (other : types.Slot) : Result Ordering := do
  ok (core.cmp.impls.OrdU32.cmp self other)

/-- [table_vrf::types::{impl core::cmp::PartialOrd<table_vrf::types::Slot> for table_vrf::types::Slot}::partial_cmp]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Slot.Insts.CoreCmpPartialOrdSlot.partial_cmp
  (self : types.Slot) (other : types.Slot) : Result (Option Ordering) := do
  let o ← types.Slot.Insts.CoreCmpOrd.cmp self other
  ok (some o)

/-- Trait implementation: [table_vrf::types::{impl core::cmp::PartialOrd<table_vrf::types::Slot> for table_vrf::types::Slot}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Slot.Insts.CoreCmpPartialOrdSlot : core.cmp.PartialOrd types.Slot
  types.Slot := {
  partialEqInst := types.Slot.Insts.CoreCmpPartialEqSlot
  partial_cmp := types.Slot.Insts.CoreCmpPartialOrdSlot.partial_cmp
}

/-- Trait implementation: [table_vrf::types::{impl core::cmp::Ord for table_vrf::types::Slot}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Slot.Insts.CoreCmpOrd : core.cmp.Ord types.Slot := {
  eqInst := types.Slot.Insts.CoreCmpEq
  partialOrdInst := types.Slot.Insts.CoreCmpPartialOrdSlot
  cmp := types.Slot.Insts.CoreCmpOrd.cmp
}

/-- [table_vrf::types::{table_vrf::types::Slot}::new]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Slot.new
  (index : Std.U32) : Result (core.result.Result types.Slot error.Error) := do
  let i ← types.SLOTS
  if index < i
  then ok (core.result.Result.Ok index)
  else ok (core.result.Result.Err error.Error.SlotOutOfRange)

/-- [table_vrf::types::{table_vrf::types::Slot}::index]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Slot.index (self : types.Slot) : Result Std.U32 := do
  ok self

/-- [table_vrf::types::{table_vrf::types::Seed}::from_bytes]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Seed.from_bytes
  (bytes : Array Std.U8 32#usize) : Result types.Seed := do
  let n ← node.NodeU32.from_bytes bytes
  ok n

/-- Trait implementation: [table_vrf::types::{impl core::clone::Clone for table_vrf::types::Output}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Output.Insts.CoreCloneClone : core.clone.Clone types.Output := {
  clone := types.Output.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::types::{impl core::marker::Copy for table_vrf::types::Output}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Output.Insts.CoreMarkerCopy : core.marker.Copy types.Output := {
  cloneInst := types.Output.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::types::{impl core::marker::StructuralPartialEq for table_vrf::types::Output}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Output.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq types.Output := {
}

/-- [table_vrf::types::{impl core::cmp::PartialEq<table_vrf::types::Output> for table_vrf::types::Output}::eq]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Output.Insts.CoreCmpPartialEqOutput.eq
  (self : types.Output) (other : types.Output) : Result Bool := do
  node.Node.Insts.CoreCmpPartialEqNode.eq core.cmp.PartialEqU32 self other

/-- Trait implementation: [table_vrf::types::{impl core::cmp::PartialEq<table_vrf::types::Output> for table_vrf::types::Output}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
impl_def types.Output.Insts.CoreCmpPartialEqOutput : core.cmp.PartialEq
  types.Output types.Output := {
  eq := types.Output.Insts.CoreCmpPartialEqOutput.eq
  ne := core.cmp.PartialEq.ne.trait_default
    types.Output.Insts.CoreCmpPartialEqOutput
}

/-- [table_vrf::types::{impl core::cmp::Eq for table_vrf::types::Output}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Output.Insts.CoreCmpEq.assert_fields_are_eq
  (self : types.Output) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::types::{impl core::cmp::Eq for table_vrf::types::Output}]
    Source: 'designs/d-hash/rust/src/types.rs' -/
@[reducible]
def _root_.table_vrf.types.Output.Insts.CoreCmpEq : core.cmp.Eq types.Output := {
  partialEqInst := types.Output.Insts.CoreCmpPartialEqOutput
  assert_fields_are_eq := types.Output.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::types::{table_vrf::types::Output}::to_bytes]:
    Source: 'designs/d-hash/rust/src/types.rs' -/
def _root_.table_vrf.types.Output.to_bytes
  (self : types.Output) : Result (Array Std.U8 32#usize) := do
  node.NodeU32.to_bytes self

end table_vrf
