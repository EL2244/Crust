-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import VrfRust.TableVrf.Funs.Chains
import VrfRust.TableVrf.Funs.Error
import VrfRust.TableVrf.Funs.LotteryDraw
import VrfRust.TableVrf.Funs.LotteryGap
import VrfRust.TableVrf.Funs.LotteryLookahead
import VrfRust.TableVrf.Funs.LotterySchedule
import VrfRust.TableVrf.Funs.LotteryTerms
import VrfRust.TableVrf.Funs.Merkle
import VrfRust.TableVrf.Funs.Node
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::lottery::verifier::{impl core::clone::Clone for table_vrf::lottery::verifier::Ticket}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.Ticket.Insts.CoreCloneClone.clone
  (self : lottery.verifier.Ticket) : Result lottery.verifier.Ticket := do
  let o ← chains.Opening.Insts.CoreCloneClone.clone self
  ok o

/-- [table_vrf::lottery::verifier::{impl core::clone::Clone for table_vrf::lottery::verifier::PublicKey}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.PublicKey.Insts.CoreCloneClone.clone
  (self : lottery.verifier.PublicKey) : Result lottery.verifier.PublicKey := do
  ok self

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::clone::Clone for table_vrf::lottery::verifier::PublicKey}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
def _root_.table_vrf.lottery.verifier.PublicKey.Insts.CoreCloneClone : core.clone.Clone
  lottery.verifier.PublicKey := {
  clone := lottery.verifier.PublicKey.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::marker::Copy for table_vrf::lottery::verifier::PublicKey}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
def _root_.table_vrf.lottery.verifier.PublicKey.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.verifier.PublicKey := {
  cloneInst := lottery.verifier.PublicKey.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::marker::StructuralPartialEq for table_vrf::lottery::verifier::PublicKey}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
def _root_.table_vrf.lottery.verifier.PublicKey.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq lottery.verifier.PublicKey := {
}

/-- [table_vrf::lottery::verifier::{impl core::cmp::PartialEq<table_vrf::lottery::verifier::PublicKey> for table_vrf::lottery::verifier::PublicKey}::eq]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  (self : lottery.verifier.PublicKey) (other : lottery.verifier.PublicKey) :
  Result Bool
  := do
  let b ←
    node.Node.Insts.CoreCmpPartialEqNode.eq core.cmp.PartialEqU32 self.root
      other.root
  if b
  then
    let b1 ←
      lottery.terms.Terms.Insts.CoreCmpPartialEqTerms.eq self.terms other.terms
    if b1
    then
      lottery.draw.Account.Insts.CoreCmpPartialEqAccount.eq self.account
        other.account
    else ok false
  else ok false

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::cmp::PartialEq<table_vrf::lottery::verifier::PublicKey> for table_vrf::lottery::verifier::PublicKey}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
impl_def lottery.verifier.PublicKey.Insts.CoreCmpPartialEqPublicKey :
  core.cmp.PartialEq lottery.verifier.PublicKey lottery.verifier.PublicKey := {
  eq := lottery.verifier.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  ne := core.cmp.PartialEq.ne.trait_default
    lottery.verifier.PublicKey.Insts.CoreCmpPartialEqPublicKey
}

/-- [table_vrf::lottery::verifier::{impl core::cmp::Eq for table_vrf::lottery::verifier::PublicKey}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.PublicKey.Insts.CoreCmpEq.assert_fields_are_eq
  (self : lottery.verifier.PublicKey) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::cmp::Eq for table_vrf::lottery::verifier::PublicKey}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
def _root_.table_vrf.lottery.verifier.PublicKey.Insts.CoreCmpEq : core.cmp.Eq
  lottery.verifier.PublicKey := {
  partialEqInst := lottery.verifier.PublicKey.Insts.CoreCmpPartialEqPublicKey
  assert_fields_are_eq :=
    lottery.verifier.PublicKey.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::BYTES]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.verifier.PublicKey.BYTES : Std.Usize := node.NodeU32.BYTES

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::from_bytes]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.PublicKey.from_bytes
  (bytes : Slice Std.U8) (terms : lottery.terms.Terms)
  (account : lottery.draw.Account) :
  Result (core.result.Result lottery.verifier.PublicKey error.Error)
  := do
  let r ← error.check_length bytes lottery.verifier.PublicKey.BYTES
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← node.read_words 8#usize bytes 0#usize
    ok (core.result.Result.Ok { root := a, terms, account })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      lottery.verifier.PublicKey (core.convert.FromSame error.Error) residual

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::to_bytes]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.PublicKey.to_bytes
  (self : lottery.verifier.PublicKey) : Result (Array Std.U8 32#usize) := do
  node.NodeU32.to_bytes self.root

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::replay]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.verifier.PublicKey.replay_loop.body
  (n : node.Node Std.U32) (t : lottery.terms.Terms) (a : lottery.draw.Account)
  (i : Std.U32) (secrets : Slice (node.Node Std.U32)) (i1 : Std.U32)
  (s : Slice (Array Std.U8 32#usize)) (gaps : lottery.gap.Gaps)
  (schedule : lottery.schedule.Schedule)
  (lookahead : lottery.lookahead.Lookahead) :
  Result (ControlFlow (lottery.schedule.Schedule × lottery.lookahead.Lookahead)
    (core.result.Result Unit error.Error))
  := do
  let i2 ← lottery.schedule.Schedule.impl.slot schedule
  if i2 <= i
  then
    let i3 ← lottery.schedule.Schedule.impl.spent schedule
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 := Slice.len secrets
    let i6 ← i5 - 1#usize
    let (r, lookahead1) ←
      lottery.lookahead.Lookahead.next_draw lookahead
        { root := n, terms := t, account := a } secrets
        { first_epoch := i1, values := s } schedule
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i7 ← lottery.gap.Gaps.gap_vartime gaps val
      let (o, schedule1) ← lottery.schedule.Schedule.advance schedule i7
      match o with
      | none => ok (cont (schedule1, lookahead1))
      | some candidate =>
        if i4 = i6
        then
          if candidate = i
          then ok (done (core.result.Result.Ok ()))
          else ok (done (core.result.Result.Err error.Error.NotScheduled))
        else ok (cont (schedule1, lookahead1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Error) residual
      ok (done r1)
  else ok (done (core.result.Result.Err error.Error.NotScheduled))

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::replay]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.verifier.PublicKey.replay_loop
  (n : node.Node Std.U32) (t : lottery.terms.Terms) (a : lottery.draw.Account)
  (i : Std.U32) (secrets : Slice (node.Node Std.U32)) (i1 : Std.U32)
  (s : Slice (Array Std.U8 32#usize)) (gaps : lottery.gap.Gaps)
  (schedule : lottery.schedule.Schedule)
  (lookahead : lottery.lookahead.Lookahead) :
  Result (core.result.Result Unit error.Error)
  := do
  loop
    (fun (schedule1, lookahead1) => lottery.verifier.PublicKey.replay_loop.body
      n t a i secrets i1 s gaps schedule1 lookahead1)
    (schedule, lookahead)

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::replay]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.PublicKey.replay
  (self : lottery.verifier.PublicKey) (slot : types.Slot)
  (secrets : Slice (node.Node Std.U32)) (beacons : lottery.draw.Beacons) :
  Result (core.result.Result Unit error.Error)
  := do
  let gaps ← lottery.gap.Gaps.new self.terms
  let i ← lottery.terms.Terms.window_of self.terms slot
  let schedule ← lottery.schedule.Schedule.at_window self.terms i
  let lookahead ← lottery.lookahead.Lookahead.new self secrets schedule
  lottery.verifier.PublicKey.replay_loop self.root self.terms self.account slot
    secrets beacons.first_epoch beacons.values gaps schedule lookahead

/-- [table_vrf::lottery::verifier::reversed]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.verifier.reversed_loop.body
  (nodes : Slice (node.Node Std.U32)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (reversed : alloc.vec.Vec (node.Node Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (node.Node Std.U32))) (alloc.vec.Vec (node.Node Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reversed)
  | some i =>
    let i1 ← count - 1#usize
    let i2 ← i1 - i
    let n ← Slice.index_usize nodes i2
    let reversed1 ← alloc.vec.Vec.push reversed n
    ok (cont (iter1, reversed1))

/-- [table_vrf::lottery::verifier::reversed]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.verifier.reversed_loop
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice (node.Node Std.U32))
  (count : Std.Usize) (reversed : alloc.vec.Vec (node.Node Std.U32)) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  loop
    (fun (iter1, reversed1) => lottery.verifier.reversed_loop.body nodes count
      iter1 reversed1)
    (iter, reversed)

/-- [table_vrf::lottery::verifier::reversed]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.reversed
  (nodes : Slice (node.Node Std.U32)) (count : Std.Usize) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  let reversed := alloc.vec.Vec.with_capacity (node.Node Std.U32) count
  lottery.verifier.reversed_loop { start := 0#usize, «end» := count } nodes
    count reversed

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::opened_secrets]: loop body 0:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[rust_loop_body]
def _root_.table_vrf.lottery.verifier.PublicKey.opened_secrets_loop.body
  (n : node.Node Std.U32) (p : merkle.Path) (i : Std.U32) (i1 : Std.U32)
  (positions : Std.U32) (iter : core.ops.range.Range Std.U32)
  (walked : alloc.vec.Vec (node.Node Std.U32)) (x : node.Node Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    (node.Node Std.U32)) × (node.Node Std.U32)) (core.result.Result
    (alloc.vec.Vec (node.Node Std.U32)) error.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (core.result.Result.Err error.Error.InvalidProof))
  | some hashes =>
    if hashes >= i1
    then
      let n1 ← merkle.Path.climb p i x
      let b ←
        node.Node.Insts.CoreCmpPartialEqNode.eq core.cmp.PartialEqU32 n1 n
      if b
      then
        let s := alloc.vec.Vec.deref walked
        let i2 ← hashes - i1
        let i3 ← lift (UScalar.cast .Usize i2)
        let i4 ← i3 + 1#usize
        let v ← lottery.verifier.reversed s i4
        ok (done (core.result.Result.Ok v))
      else
        let walked1 ←
          if hashes < positions
          then alloc.vec.Vec.push walked x
          else ok walked
        let x1 ← hash.step x
        ok (cont (iter1, walked1, x1))
    else
      let walked1 ←
        if hashes < positions
        then alloc.vec.Vec.push walked x
        else ok walked
      let x1 ← hash.step x
      ok (cont (iter1, walked1, x1))

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::opened_secrets]: loop 0:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[rust_loop]
def _root_.table_vrf.lottery.verifier.PublicKey.opened_secrets_loop
  (iter : core.ops.range.Range Std.U32) (n : node.Node Std.U32)
  (p : merkle.Path) (i : Std.U32) (i1 : Std.U32) (positions : Std.U32)
  (walked : alloc.vec.Vec (node.Node Std.U32)) (x : node.Node Std.U32) :
  Result (core.result.Result (alloc.vec.Vec (node.Node Std.U32)) error.Error)
  := do
  loop
    (fun (iter1, walked1, x1) =>
      lottery.verifier.PublicKey.opened_secrets_loop.body n p i i1 positions
      iter1 walked1 x1)
    (iter, walked, x)

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::opened_secrets]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.PublicKey.opened_secrets
  (self : lottery.verifier.PublicKey) (window : Std.U32)
  (ticket : lottery.verifier.Ticket) :
  Result (core.result.Result (alloc.vec.Vec (node.Node Std.U32)) error.Error)
  := do
  let i ← merkle.Path.height ticket.path
  let i1 ← lottery.terms.Terms.tree_height self.terms
  if i != i1
  then ok (core.result.Result.Err error.Error.InvalidProof)
  else
    let first ← lottery.terms.Terms.position self.terms window 0#u32
    let s ← lottery.terms.Terms.impl.shape self.terms
    let i2 ← first.step + s.positions
    lottery.verifier.PublicKey.opened_secrets_loop
      { start := 0#u32, «end» := i2 } self.root ticket.path first.chain
      first.step s.positions (alloc.vec.Vec.new (node.Node Std.U32))
      ticket.secret

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::PublicKey}::verify]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.PublicKey.verify
  (self : lottery.verifier.PublicKey) (slot : types.Slot)
  (rate : lottery.terms.Rate) (beacons : lottery.draw.Beacons)
  (ticket : lottery.verifier.Ticket) :
  Result (core.result.Result types.Output error.Error)
  := do
  let r ← lottery.terms.Terms.threshold self.terms rate
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let window ← lottery.terms.Terms.window_of self.terms slot
    let epoch ← lottery.terms.Terms.epoch_of self.terms slot
    let r1 ← lottery.draw.Beacons.get beacons epoch
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← lottery.verifier.PublicKey.opened_secrets self window ticket
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref val2
        let r3 ← lottery.verifier.PublicKey.replay self slot s beacons
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i := alloc.vec.Vec.len val2
          let i1 ← lift (UScalar.cast .U32 i)
          let i2 ← i1 - 1#u32
          let p ← lottery.terms.Terms.position self.terms window i2
          let account ← lottery.draw.Account.node self.account
          let draws ← hash.draws self.root account p.chain p.step ticket.secret
          let n ← hash.value_draw draws epoch val1
          let b ← lottery.terms.Threshold.admits val n
          if b
          then ok (core.result.Result.Ok n)
          else ok (core.result.Result.Err error.Error.LosingTicket)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            types.Output (core.convert.FromSame error.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          types.Output (core.convert.FromSame error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        types.Output (core.convert.FromSame error.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      types.Output (core.convert.FromSame error.Error) residual

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::clone::Clone for table_vrf::lottery::verifier::Ticket}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
def _root_.table_vrf.lottery.verifier.Ticket.Insts.CoreCloneClone : core.clone.Clone
  lottery.verifier.Ticket := {
  clone := lottery.verifier.Ticket.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::marker::StructuralPartialEq for table_vrf::lottery::verifier::Ticket}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
def _root_.table_vrf.lottery.verifier.Ticket.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq lottery.verifier.Ticket := {
}

/-- [table_vrf::lottery::verifier::{impl core::cmp::PartialEq<table_vrf::lottery::verifier::Ticket> for table_vrf::lottery::verifier::Ticket}::eq]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.Ticket.Insts.CoreCmpPartialEqTicket.eq
  (self : lottery.verifier.Ticket) (other : lottery.verifier.Ticket) :
  Result Bool
  := do
  chains.Opening.Insts.CoreCmpPartialEqOpening.eq self other

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::cmp::PartialEq<table_vrf::lottery::verifier::Ticket> for table_vrf::lottery::verifier::Ticket}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
impl_def lottery.verifier.Ticket.Insts.CoreCmpPartialEqTicket :
  core.cmp.PartialEq lottery.verifier.Ticket lottery.verifier.Ticket := {
  eq := lottery.verifier.Ticket.Insts.CoreCmpPartialEqTicket.eq
  ne := core.cmp.PartialEq.ne.trait_default
    lottery.verifier.Ticket.Insts.CoreCmpPartialEqTicket
}

/-- [table_vrf::lottery::verifier::{impl core::cmp::Eq for table_vrf::lottery::verifier::Ticket}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.Ticket.Insts.CoreCmpEq.assert_fields_are_eq
  (self : lottery.verifier.Ticket) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::lottery::verifier::{impl core::cmp::Eq for table_vrf::lottery::verifier::Ticket}]
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
@[reducible]
def _root_.table_vrf.lottery.verifier.Ticket.Insts.CoreCmpEq : core.cmp.Eq
  lottery.verifier.Ticket := {
  partialEqInst := lottery.verifier.Ticket.Insts.CoreCmpPartialEqTicket
  assert_fields_are_eq :=
    lottery.verifier.Ticket.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::Ticket}::from_bytes]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.Ticket.from_bytes
  (bytes : Slice Std.U8) (terms : lottery.terms.Terms) :
  Result (core.result.Result lottery.verifier.Ticket error.Error)
  := do
  let i ← lottery.terms.Terms.tree_height terms
  let r ← chains.Opening.read bytes i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      lottery.verifier.Ticket (core.convert.FromSame error.Error) residual

/-- [table_vrf::lottery::verifier::{table_vrf::lottery::verifier::Ticket}::to_bytes]:
    Source: 'designs/d-hash/rust/src/lottery/verifier.rs' -/
def _root_.table_vrf.lottery.verifier.Ticket.to_bytes
  (self : lottery.verifier.Ticket) : Result (alloc.vec.Vec Std.U8) := do
  let i ← merkle.Path.height self.path
  let i1 ← chains.Opening.size i
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let s1 ← chains.Opening.write self s
  ok (deref_mut_back s1)

end table_vrf
