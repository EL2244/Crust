-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import VrfRust.TableVrf.Funs.Chains
import VrfRust.TableVrf.Funs.Error
import VrfRust.TableVrf.Funs.Merkle
import VrfRust.TableVrf.Funs.Node
import VrfRust.TableVrf.Funs.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::chain_tree::HEIGHT]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[global_simps, irreducible] def _root_.table_vrf.chain_tree.HEIGHT : Std.Usize := 10#usize

/-- [table_vrf::chain_tree::CHAINS]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.chain_tree.CHAINS : Result Std.U32 := 1#u32 <<< chain_tree.HEIGHT

/-- [table_vrf::chain_tree::CHAIN_LENGTH]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.chain_tree.CHAIN_LENGTH : Result Std.U32 := do
  let i ← types.SLOTS
  let i1 ← chain_tree.CHAINS
  i / i1

/-- [table_vrf::chain_tree::{impl core::clone::Clone for table_vrf::chain_tree::Layout}::clone]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Layout.Insts.CoreCloneClone.clone
  (self : chain_tree.Layout) : Result chain_tree.Layout := do
  ok self

/-- Trait implementation: [table_vrf::chain_tree::{impl core::clone::Clone for table_vrf::chain_tree::Layout}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.Layout.Insts.CoreCloneClone : core.clone.Clone chain_tree.Layout
  := {
  clone := chain_tree.Layout.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::chain_tree::{impl core::marker::Copy for table_vrf::chain_tree::Layout}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.Layout.Insts.CoreMarkerCopy : core.marker.Copy chain_tree.Layout
  := {
  cloneInst := chain_tree.Layout.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::chain_tree::{impl core::marker::StructuralPartialEq for table_vrf::chain_tree::Layout}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.Layout.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq chain_tree.Layout := {
}

/-- [table_vrf::chain_tree::{impl core::cmp::PartialEq<table_vrf::chain_tree::Layout> for table_vrf::chain_tree::Layout}::eq]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Layout.Insts.CoreCmpPartialEqLayout.eq
  (self : chain_tree.Layout) (other : chain_tree.Layout) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [table_vrf::chain_tree::{impl core::cmp::PartialEq<table_vrf::chain_tree::Layout> for table_vrf::chain_tree::Layout}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
impl_def chain_tree.Layout.Insts.CoreCmpPartialEqLayout : core.cmp.PartialEq
  chain_tree.Layout chain_tree.Layout := {
  eq := chain_tree.Layout.Insts.CoreCmpPartialEqLayout.eq
  ne := core.cmp.PartialEq.ne.trait_default
    chain_tree.Layout.Insts.CoreCmpPartialEqLayout
}

/-- [table_vrf::chain_tree::{impl core::cmp::Eq for table_vrf::chain_tree::Layout}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Layout.Insts.CoreCmpEq.assert_fields_are_eq
  (self : chain_tree.Layout) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::chain_tree::{impl core::cmp::Eq for table_vrf::chain_tree::Layout}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.Layout.Insts.CoreCmpEq : core.cmp.Eq chain_tree.Layout := {
  partialEqInst := chain_tree.Layout.Insts.CoreCmpPartialEqLayout
  assert_fields_are_eq :=
    chain_tree.Layout.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::Layout}::position]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Layout.position
  (self : chain_tree.Layout) (slot : types.Slot) : Result chains.Position := do
  let (chain, earlier) ←
    match self with
    | chain_tree.Layout.Consecutive =>
      do
      let i ← chain_tree.CHAIN_LENGTH
      let i1 ← slot / i
      let i2 ← chain_tree.CHAIN_LENGTH
      let i3 ← slot % i2
      ok (i1, i3)
    | chain_tree.Layout.Interleaved =>
      do
      let i ← chain_tree.CHAINS
      let i1 ← slot % i
      let i2 ← chain_tree.CHAINS
      let i3 ← slot / i2
      ok (i1, i3)
  let i ← earlier + 1#u32
  ok { chain, step := i }

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::SecretKey}::generate]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.SecretKey.generate
  (seed : types.Seed) (layout : chain_tree.Layout) :
  Result chain_tree.SecretKey
  := do
  let i ← chain_tree.CHAINS
  let i1 ← chain_tree.CHAIN_LENGTH
  let chains1 ← chains.Chains.generate seed i i1
  ok { chains := chains1, layout }

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::SecretKey}::public_key]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.SecretKey.public_key
  (self : chain_tree.SecretKey) : Result chain_tree.PublicKey := do
  let n ← chains.Chains.root self.chains
  ok { root := n, layout := self.layout }

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::PublicKey}::output]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.PublicKey.output
  (self : chain_tree.PublicKey) (position : chains.Position)
  (secret : node.Node Std.U32) (message : Slice Std.U8) :
  Result types.Output
  := do
  let n ←
    hash.chain_output self.root position.chain position.step secret message
  ok n

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::SecretKey}::secret]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.SecretKey.secret
  (self : chain_tree.SecretKey) (position : chains.Position) :
  Result ((node.Node Std.U32) × chain_tree.SecretKey)
  := do
  match self.layout with
  | chain_tree.Layout.Consecutive =>
    let (n, c) ← chains.Chains.cached_secret self.chains position
    ok (n, { chains := c, layout := chain_tree.Layout.Consecutive })
  | chain_tree.Layout.Interleaved =>
    let n ← chains.Chains.secret self.chains position
    ok (n, self)

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::SecretKey}::evaluate]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.SecretKey.evaluate
  (self : chain_tree.SecretKey) (slot : types.Slot) (message : Slice Std.U8) :
  Result (types.Output × chain_tree.SecretKey)
  := do
  let position ← chain_tree.Layout.position self.layout slot
  let (secret, self1) ← chain_tree.SecretKey.secret self position
  let pk ← chain_tree.SecretKey.public_key self1
  let o ← chain_tree.PublicKey.output pk position secret message
  ok (o, self1)

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::SecretKey}::prove]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.SecretKey.prove
  (self : chain_tree.SecretKey) (slot : types.Slot) :
  Result (chain_tree.Proof × chain_tree.SecretKey)
  := do
  let position ← chain_tree.Layout.position self.layout slot
  let (secret, self1) ← chain_tree.SecretKey.secret self position
  let o ← chains.Chains.open self1.chains position.chain secret
  ok (o, self1)

/-- [table_vrf::chain_tree::{impl core::clone::Clone for table_vrf::chain_tree::PublicKey}::clone]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.PublicKey.Insts.CoreCloneClone.clone
  (self : chain_tree.PublicKey) : Result chain_tree.PublicKey := do
  ok self

/-- Trait implementation: [table_vrf::chain_tree::{impl core::clone::Clone for table_vrf::chain_tree::PublicKey}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.PublicKey.Insts.CoreCloneClone : core.clone.Clone
  chain_tree.PublicKey := {
  clone := chain_tree.PublicKey.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::chain_tree::{impl core::marker::Copy for table_vrf::chain_tree::PublicKey}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.PublicKey.Insts.CoreMarkerCopy : core.marker.Copy
  chain_tree.PublicKey := {
  cloneInst := chain_tree.PublicKey.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::chain_tree::{impl core::marker::StructuralPartialEq for table_vrf::chain_tree::PublicKey}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.PublicKey.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq chain_tree.PublicKey := {
}

/-- [table_vrf::chain_tree::{impl core::cmp::PartialEq<table_vrf::chain_tree::PublicKey> for table_vrf::chain_tree::PublicKey}::eq]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  (self : chain_tree.PublicKey) (other : chain_tree.PublicKey) :
  Result Bool
  := do
  let b ←
    node.Node.Insts.CoreCmpPartialEqNode.eq core.cmp.PartialEqU32 self.root
      other.root
  if b
  then
    chain_tree.Layout.Insts.CoreCmpPartialEqLayout.eq self.layout other.layout
  else ok false

/-- Trait implementation: [table_vrf::chain_tree::{impl core::cmp::PartialEq<table_vrf::chain_tree::PublicKey> for table_vrf::chain_tree::PublicKey}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
impl_def chain_tree.PublicKey.Insts.CoreCmpPartialEqPublicKey :
  core.cmp.PartialEq chain_tree.PublicKey chain_tree.PublicKey := {
  eq := chain_tree.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  ne := core.cmp.PartialEq.ne.trait_default
    chain_tree.PublicKey.Insts.CoreCmpPartialEqPublicKey
}

/-- [table_vrf::chain_tree::{impl core::cmp::Eq for table_vrf::chain_tree::PublicKey}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.PublicKey.Insts.CoreCmpEq.assert_fields_are_eq
  (self : chain_tree.PublicKey) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::chain_tree::{impl core::cmp::Eq for table_vrf::chain_tree::PublicKey}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.PublicKey.Insts.CoreCmpEq : core.cmp.Eq chain_tree.PublicKey
  := {
  partialEqInst := chain_tree.PublicKey.Insts.CoreCmpPartialEqPublicKey
  assert_fields_are_eq :=
    chain_tree.PublicKey.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::PublicKey}::BYTES]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.chain_tree.PublicKey.BYTES : Std.Usize := node.NodeU32.BYTES

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::PublicKey}::from_bytes]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.PublicKey.from_bytes
  (bytes : Slice Std.U8) (layout : chain_tree.Layout) :
  Result (core.result.Result chain_tree.PublicKey error.Error)
  := do
  let r ← error.check_length bytes chain_tree.PublicKey.BYTES
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← node.read_words 8#usize bytes 0#usize
    ok (core.result.Result.Ok { root := a, layout })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      chain_tree.PublicKey (core.convert.FromSame error.Error) residual

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::PublicKey}::to_bytes]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.PublicKey.to_bytes
  (self : chain_tree.PublicKey) : Result (Array Std.U8 32#usize) := do
  node.NodeU32.to_bytes self.root

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::PublicKey}::verify]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.PublicKey.verify
  (self : chain_tree.PublicKey) (slot : types.Slot) (message : Slice Std.U8)
  (proof : chain_tree.Proof) :
  Result (core.result.Result types.Output error.Error)
  := do
  let position ← chain_tree.Layout.position self.layout slot
  let head ← chains.walk proof.secret position.step
  let n ← merkle.Path.climb proof.path position.chain head
  let b ←
    core.cmp.PartialEq.ne.trait_default (node.Node.Insts.CoreCmpPartialEqNode
      core.cmp.PartialEqU32) n self.root
  if b
  then ok (core.result.Result.Err error.Error.InvalidProof)
  else
    let o ← chain_tree.PublicKey.output self position proof.secret message
    ok (core.result.Result.Ok o)

/-- [table_vrf::chain_tree::{impl core::clone::Clone for table_vrf::chain_tree::Proof}::clone]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Proof.Insts.CoreCloneClone.clone
  (self : chain_tree.Proof) : Result chain_tree.Proof := do
  let o ← chains.Opening.Insts.CoreCloneClone.clone self
  ok o

/-- Trait implementation: [table_vrf::chain_tree::{impl core::clone::Clone for table_vrf::chain_tree::Proof}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.Proof.Insts.CoreCloneClone : core.clone.Clone chain_tree.Proof
  := {
  clone := chain_tree.Proof.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::chain_tree::{impl core::marker::StructuralPartialEq for table_vrf::chain_tree::Proof}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.Proof.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq chain_tree.Proof := {
}

/-- [table_vrf::chain_tree::{impl core::cmp::PartialEq<table_vrf::chain_tree::Proof> for table_vrf::chain_tree::Proof}::eq]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Proof.Insts.CoreCmpPartialEqProof.eq
  (self : chain_tree.Proof) (other : chain_tree.Proof) : Result Bool := do
  chains.Opening.Insts.CoreCmpPartialEqOpening.eq self other

/-- Trait implementation: [table_vrf::chain_tree::{impl core::cmp::PartialEq<table_vrf::chain_tree::Proof> for table_vrf::chain_tree::Proof}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
impl_def chain_tree.Proof.Insts.CoreCmpPartialEqProof : core.cmp.PartialEq
  chain_tree.Proof chain_tree.Proof := {
  eq := chain_tree.Proof.Insts.CoreCmpPartialEqProof.eq
  ne := core.cmp.PartialEq.ne.trait_default
    chain_tree.Proof.Insts.CoreCmpPartialEqProof
}

/-- [table_vrf::chain_tree::{impl core::cmp::Eq for table_vrf::chain_tree::Proof}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Proof.Insts.CoreCmpEq.assert_fields_are_eq
  (self : chain_tree.Proof) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::chain_tree::{impl core::cmp::Eq for table_vrf::chain_tree::Proof}]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[reducible]
def _root_.table_vrf.chain_tree.Proof.Insts.CoreCmpEq : core.cmp.Eq chain_tree.Proof := {
  partialEqInst := chain_tree.Proof.Insts.CoreCmpPartialEqProof
  assert_fields_are_eq := chain_tree.Proof.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::Proof}::BYTES]
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.chain_tree.Proof.BYTES : Result Std.Usize :=
  chains.Opening.size chain_tree.HEIGHT

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::Proof}::from_bytes]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Proof.from_bytes
  (bytes : Slice Std.U8) :
  Result (core.result.Result chain_tree.Proof error.Error)
  := do
  let r ← chains.Opening.read bytes chain_tree.HEIGHT
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      chain_tree.Proof (core.convert.FromSame error.Error) residual

/-- [table_vrf::chain_tree::{table_vrf::chain_tree::Proof}::to_bytes]:
    Source: 'designs/d-hash/rust/src/chain_tree.rs' -/
def _root_.table_vrf.chain_tree.Proof.to_bytes
  (self : chain_tree.Proof) : Result (Array Std.U8 352#usize) := do
  let bytes := Array.repeat 352#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← chains.Opening.write self s
  ok (to_slice_mut_back s1)

end table_vrf
