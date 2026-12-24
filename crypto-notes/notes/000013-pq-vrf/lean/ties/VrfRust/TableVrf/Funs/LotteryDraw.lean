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

/-- [table_vrf::lottery::draw::{impl core::clone::Clone for table_vrf::lottery::draw::Account}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
def _root_.table_vrf.lottery.draw.Account.Insts.CoreCloneClone.clone
  (self : lottery.draw.Account) : Result lottery.draw.Account := do
  ok self

/-- Trait implementation: [table_vrf::lottery::draw::{impl core::clone::Clone for table_vrf::lottery::draw::Account}]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
@[reducible]
def _root_.table_vrf.lottery.draw.Account.Insts.CoreCloneClone : core.clone.Clone
  lottery.draw.Account := {
  clone := lottery.draw.Account.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::draw::{impl core::marker::Copy for table_vrf::lottery::draw::Account}]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
@[reducible]
def _root_.table_vrf.lottery.draw.Account.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.draw.Account := {
  cloneInst := lottery.draw.Account.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::lottery::draw::{impl core::marker::StructuralPartialEq for table_vrf::lottery::draw::Account}]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
@[reducible]
def _root_.table_vrf.lottery.draw.Account.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq lottery.draw.Account := {
}

/-- [table_vrf::lottery::draw::{impl core::cmp::PartialEq<table_vrf::lottery::draw::Account> for table_vrf::lottery::draw::Account}::eq]:
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
def _root_.table_vrf.lottery.draw.Account.Insts.CoreCmpPartialEqAccount.eq
  (self : lottery.draw.Account) (other : lottery.draw.Account) :
  Result Bool
  := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self other

/-- Trait implementation: [table_vrf::lottery::draw::{impl core::cmp::PartialEq<table_vrf::lottery::draw::Account> for table_vrf::lottery::draw::Account}]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
@[reducible]
impl_def lottery.draw.Account.Insts.CoreCmpPartialEqAccount :
  core.cmp.PartialEq lottery.draw.Account lottery.draw.Account := {
  eq := lottery.draw.Account.Insts.CoreCmpPartialEqAccount.eq
  ne := core.cmp.PartialEq.ne.trait_default
    lottery.draw.Account.Insts.CoreCmpPartialEqAccount
}

/-- [table_vrf::lottery::draw::{impl core::cmp::Eq for table_vrf::lottery::draw::Account}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
def _root_.table_vrf.lottery.draw.Account.Insts.CoreCmpEq.assert_fields_are_eq
  (self : lottery.draw.Account) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::lottery::draw::{impl core::cmp::Eq for table_vrf::lottery::draw::Account}]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
@[reducible]
def _root_.table_vrf.lottery.draw.Account.Insts.CoreCmpEq : core.cmp.Eq lottery.draw.Account
  := {
  partialEqInst := lottery.draw.Account.Insts.CoreCmpPartialEqAccount
  assert_fields_are_eq :=
    lottery.draw.Account.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::lottery::draw::{table_vrf::lottery::draw::Account}::node]:
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
def _root_.table_vrf.lottery.draw.Account.node
  (self : lottery.draw.Account) : Result (node.Node Std.U32) := do
  node.NodeU32.from_bytes self

/-- [table_vrf::lottery::draw::{impl core::clone::Clone for table_vrf::lottery::draw::Beacons<'a>}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
def _root_.table_vrf.lottery.draw.Beacons.Insts.CoreCloneClone.clone
  (self : lottery.draw.Beacons) : Result lottery.draw.Beacons := do
  ok self

/-- Trait implementation: [table_vrf::lottery::draw::{impl core::clone::Clone for table_vrf::lottery::draw::Beacons<'a>}]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
@[reducible]
def _root_.table_vrf.lottery.draw.Beacons.Insts.CoreCloneClone : core.clone.Clone
  lottery.draw.Beacons := {
  clone := lottery.draw.Beacons.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::draw::{impl core::marker::Copy for table_vrf::lottery::draw::Beacons<'a>}]
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
@[reducible]
def _root_.table_vrf.lottery.draw.Beacons.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.draw.Beacons := {
  cloneInst := lottery.draw.Beacons.Insts.CoreCloneClone
}

/-- [table_vrf::lottery::draw::{table_vrf::lottery::draw::Beacons<'a>}::starting_at]:
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
def _root_.table_vrf.lottery.draw.Beacons.starting_at
  (first_epoch : Std.U32) (values : Slice (Array Std.U8 32#usize)) :
  Result lottery.draw.Beacons
  := do
  ok { first_epoch, values }

/-- [table_vrf::lottery::draw::{table_vrf::lottery::draw::Beacons<'a>}::end_before]:
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
def _root_.table_vrf.lottery.draw.Beacons.end_before
  (self : lottery.draw.Beacons) (epoch : Std.U32) : Result Bool := do
  if epoch >= self.first_epoch
  then
    let i ← epoch - self.first_epoch
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 := Slice.len self.values
    ok (i1 >= i2)
  else ok false

/-- [table_vrf::lottery::draw::{table_vrf::lottery::draw::Beacons<'a>}::get]:
    Source: 'designs/d-hash/rust/src/lottery/draw.rs' -/
def _root_.table_vrf.lottery.draw.Beacons.get
  (self : lottery.draw.Beacons) (epoch : Std.U32) :
  Result (core.result.Result (node.Node Std.U32) error.Error)
  := do
  if epoch < self.first_epoch
  then ok (core.result.Result.Err error.Error.MissingBeacon)
  else
    let b ← lottery.draw.Beacons.end_before self epoch
    if b
    then ok (core.result.Result.Err error.Error.MissingBeacon)
    else
      let i ← epoch - self.first_epoch
      let index ← lift (UScalar.cast .Usize i)
      let a ← Slice.index_usize self.values index
      let n ← node.NodeU32.from_bytes a
      ok (core.result.Result.Ok n)

end table_vrf
