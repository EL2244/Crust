-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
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

/-- [table_vrf::table::HALF_BYTES]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[global_simps, irreducible] def _root_.table_vrf.table.HALF_BYTES : Std.Usize := 16#usize

/-- [table_vrf::table::HEIGHT]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[global_simps, irreducible] def _root_.table_vrf.table.HEIGHT : Std.Usize := 20#usize

/-- [table_vrf::table::SUBTREE_SLOTS]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[global_simps, irreducible] def _root_.table_vrf.table.SUBTREE_SLOTS : Std.U32 := 1024#u32

/-- [table_vrf::table::{table_vrf::table::Subtree}::root]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.Subtree.root
  (self : table.Subtree) : Result (node.Node Std.U32) := do
  merkle.Tree.root node.NodeU32.Insts.Table_vrfMerkleBranch self.upper

/-- [table_vrf::table::{table_vrf::table::Subtree}::LANE_SLOTS]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.table.Subtree.LANE_SLOTS : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 node.LANES)
  table.SUBTREE_SLOTS / i

/-- [table_vrf::table::{table_vrf::table::Subtree}::build]: loop body 0:
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[rust_loop_body]
def _root_.table_vrf.table.Subtree.build_loop.body
  (salt : Array Std.U32 4#usize) (first : Std.U32)
  (iter : core.ops.range.Range Std.U32) (seed : types.Seed)
  (leaves : alloc.vec.Vec (node.Node node.Lanes)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × types.Seed ×
    (alloc.vec.Vec (node.Node node.Lanes))) (alloc.vec.Vec (node.Node
    node.Lanes)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done leaves)
  | some offset =>
    let i ← first + offset
    let i1 ← table.Subtree.LANE_SLOTS
    let slots ← node.Lanes.counting i i1
    let secrets ← hash.table_secret_lanes seed slots
    let n ← hash.leaf_lanes salt slots secrets
    let leaves1 ← alloc.vec.Vec.push leaves n
    ok (cont (iter1, seed, leaves1))

/-- [table_vrf::table::{table_vrf::table::Subtree}::build]: loop 0:
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[rust_loop]
def _root_.table_vrf.table.Subtree.build_loop
  (iter : core.ops.range.Range Std.U32) (seed : types.Seed)
  (salt : Array Std.U32 4#usize) (first : Std.U32)
  (leaves : alloc.vec.Vec (node.Node node.Lanes)) :
  Result (alloc.vec.Vec (node.Node node.Lanes))
  := do
  loop
    (fun (iter1, seed1, leaves1) => table.Subtree.build_loop.body salt first
      iter1 seed1 leaves1)
    (iter, seed, leaves)

/-- [table_vrf::table::{table_vrf::table::Subtree}::build]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.Subtree.build
  (seed : types.Seed) (salt : Array Std.U32 4#usize) (index : Std.U32) :
  Result table.Subtree
  := do
  let first ← index * table.SUBTREE_SLOTS
  let i ← table.Subtree.LANE_SLOTS
  let i1 ← lift (UScalar.cast .Usize i)
  let leaves := alloc.vec.Vec.with_capacity (node.Node node.Lanes) i1
  let i2 ← table.Subtree.LANE_SLOTS
  let leaves1 ←
    table.Subtree.build_loop { start := 0#u32, «end» := i2 } seed salt first
      leaves
  let lower ←
    merkle.Tree.new node.NodeLanes.Insts.Table_vrfMerkleBranch leaves1
  let roots := alloc.vec.Vec.with_capacity (node.Node Std.U32) node.LANES
  let n ← merkle.Tree.root node.NodeLanes.Insts.Table_vrfMerkleBranch lower
  let roots1 ← node.NodeLanes.append_lanes n node.LANES roots
  let upper ← merkle.Tree.new node.NodeU32.Insts.Table_vrfMerkleBranch roots1
  ok { lower, upper }

/-- [table_vrf::table::{table_vrf::table::SecretKey}::generate]: loop body 0:
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[rust_loop_body]
def _root_.table_vrf.table.SecretKey.generate_loop.body
  (n : node.Node Std.U32) (salt : Array Std.U32 4#usize)
  (iter : core.ops.range.Range Std.U32)
  (roots : alloc.vec.Vec (node.Node Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    (node.Node Std.U32))) (alloc.vec.Vec (node.Node Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done roots)
  | some index =>
    let s ← table.Subtree.build n salt index
    let n1 ← table.Subtree.root s
    let roots1 ← alloc.vec.Vec.push roots n1
    ok (cont (iter1, roots1))

/-- [table_vrf::table::{table_vrf::table::SecretKey}::generate]: loop 0:
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[rust_loop]
def _root_.table_vrf.table.SecretKey.generate_loop
  (iter : core.ops.range.Range Std.U32) (n : node.Node Std.U32)
  (salt : Array Std.U32 4#usize) (roots : alloc.vec.Vec (node.Node Std.U32)) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  loop
    (fun (iter1, roots1) => table.SecretKey.generate_loop.body n salt iter1
      roots1)
    (iter, roots)

/-- [table_vrf::table::{table_vrf::table::SecretKey}::generate]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.SecretKey.generate (seed : types.Seed) : Result table.SecretKey := do
  let salt ← hash.salt seed
  let i ← types.SLOTS
  let i1 ← i / table.SUBTREE_SLOTS
  let roots ←
    table.SecretKey.generate_loop { start := 0#u32, «end» := i1 } seed salt
      (alloc.vec.Vec.new (node.Node Std.U32))
  let top ← merkle.Tree.new node.NodeU32.Insts.Table_vrfMerkleBranch roots
  let n ← merkle.Tree.root node.NodeU32.Insts.Table_vrfMerkleBranch top
  ok { seed := seed, top, public_key := { salt, root := n } }

/-- [table_vrf::table::{table_vrf::table::SecretKey}::public_key]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.SecretKey.impl.public_key
  (self : table.SecretKey) : Result table.PublicKey := do
  ok self.public_key

/-- [table_vrf::table::{table_vrf::table::PublicKey}::output]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.PublicKey.output
  (self : table.PublicKey) (slot : types.Slot) (secret : Array Std.U32 4#usize)
  (message : Slice Std.U8) :
  Result types.Output
  := do
  let n ← hash.table_output self.salt self.root slot secret message
  ok n

/-- [table_vrf::table::{table_vrf::table::SecretKey}::evaluate]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.SecretKey.evaluate
  (self : table.SecretKey) (slot : types.Slot) (message : Slice Std.U8) :
  Result types.Output
  := do
  let n := self.seed
  let secret ← hash.table_secret n slot
  table.PublicKey.output self.public_key slot secret message

/-- [table_vrf::table::{table_vrf::table::Subtree}::append_siblings]: loop body 0:
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[rust_loop_body]
def _root_.table_vrf.table.Subtree.append_siblings_loop.body
  (lane : Std.U32) (lower : alloc.vec.Vec (node.Node node.Lanes))
  (iter : core.ops.range.Range Std.Usize)
  (siblings : alloc.vec.Vec (node.Node Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (node.Node Std.U32))) (alloc.vec.Vec (node.Node Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done siblings)
  | some level =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (node.Node
        node.Lanes)) lower level
    let i ← lift (UScalar.cast .Usize lane)
    let n1 ← node.NodeLanes.lane n i
    let siblings1 ← alloc.vec.Vec.push siblings n1
    ok (cont (iter1, siblings1))

/-- [table_vrf::table::{table_vrf::table::Subtree}::append_siblings]: loop 0:
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[rust_loop]
def _root_.table_vrf.table.Subtree.append_siblings_loop
  (iter : core.ops.range.Range Std.Usize)
  (siblings : alloc.vec.Vec (node.Node Std.U32)) (lane : Std.U32)
  (lower : alloc.vec.Vec (node.Node node.Lanes)) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  loop
    (fun (iter1, siblings1) => table.Subtree.append_siblings_loop.body lane
      lower iter1 siblings1)
    (iter, siblings)

/-- [table_vrf::table::{table_vrf::table::Subtree}::append_siblings]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.Subtree.append_siblings
  (self : table.Subtree) (leaf : Std.U32)
  (siblings : alloc.vec.Vec (node.Node Std.U32)) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  let i ← table.Subtree.LANE_SLOTS
  let lane ← leaf / i
  let i1 ← table.Subtree.LANE_SLOTS
  let offset ← leaf % i1
  let lower ←
    merkle.Tree.append_siblings node.NodeLanes.Insts.Table_vrfMerkleBranch
      self.lower offset (alloc.vec.Vec.new (node.Node node.Lanes))
  let i2 := alloc.vec.Vec.len lower
  let siblings1 ←
    table.Subtree.append_siblings_loop { start := 0#usize, «end» := i2 }
      siblings lane lower
  merkle.Tree.append_siblings node.NodeU32.Insts.Table_vrfMerkleBranch
    self.upper lane siblings1

/-- [table_vrf::table::{table_vrf::table::SecretKey}::prove]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.SecretKey.prove
  (self : table.SecretKey) (slot : types.Slot) : Result table.Proof := do
  let index ← slot / table.SUBTREE_SLOTS
  let leaf ← slot % table.SUBTREE_SLOTS
  let subtree ← table.Subtree.build self.seed self.public_key.salt index
  let siblings := alloc.vec.Vec.with_capacity (node.Node Std.U32) table.HEIGHT
  let siblings1 ← table.Subtree.append_siblings subtree leaf siblings
  let siblings2 ←
    merkle.Tree.append_siblings node.NodeU32.Insts.Table_vrfMerkleBranch
      self.top index siblings1
  let n := self.seed
  let a ← hash.table_secret n slot
  ok { secret := a, path := siblings2 }

/-- [table_vrf::table::{impl core::clone::Clone for table_vrf::table::PublicKey}::clone]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.PublicKey.Insts.CoreCloneClone.clone
  (self : table.PublicKey) : Result table.PublicKey := do
  ok self

/-- Trait implementation: [table_vrf::table::{impl core::clone::Clone for table_vrf::table::PublicKey}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
def _root_.table_vrf.table.PublicKey.Insts.CoreCloneClone : core.clone.Clone table.PublicKey
  := {
  clone := table.PublicKey.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::table::{impl core::marker::Copy for table_vrf::table::PublicKey}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
def _root_.table_vrf.table.PublicKey.Insts.CoreMarkerCopy : core.marker.Copy table.PublicKey
  := {
  cloneInst := table.PublicKey.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::table::{impl core::marker::StructuralPartialEq for table_vrf::table::PublicKey}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
def _root_.table_vrf.table.PublicKey.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq table.PublicKey := {
}

/-- [table_vrf::table::{impl core::cmp::PartialEq<table_vrf::table::PublicKey> for table_vrf::table::PublicKey}::eq]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  (self : table.PublicKey) (other : table.PublicKey) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self.salt
      other.salt
  if b
  then
    node.Node.Insts.CoreCmpPartialEqNode.eq core.cmp.PartialEqU32 self.root
      other.root
  else ok false

/-- Trait implementation: [table_vrf::table::{impl core::cmp::PartialEq<table_vrf::table::PublicKey> for table_vrf::table::PublicKey}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
impl_def table.PublicKey.Insts.CoreCmpPartialEqPublicKey : core.cmp.PartialEq
  table.PublicKey table.PublicKey := {
  eq := table.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  ne := core.cmp.PartialEq.ne.trait_default
    table.PublicKey.Insts.CoreCmpPartialEqPublicKey
}

/-- [table_vrf::table::{impl core::cmp::Eq for table_vrf::table::PublicKey}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.PublicKey.Insts.CoreCmpEq.assert_fields_are_eq
  (self : table.PublicKey) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::table::{impl core::cmp::Eq for table_vrf::table::PublicKey}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
def _root_.table_vrf.table.PublicKey.Insts.CoreCmpEq : core.cmp.Eq table.PublicKey := {
  partialEqInst := table.PublicKey.Insts.CoreCmpPartialEqPublicKey
  assert_fields_are_eq := table.PublicKey.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::table::{table_vrf::table::PublicKey}::BYTES]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.table.PublicKey.BYTES : Result Std.Usize :=
  table.HALF_BYTES + node.NodeU32.BYTES

/-- [table_vrf::table::{table_vrf::table::PublicKey}::from_bytes]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.PublicKey.from_bytes
  (bytes : Slice Std.U8) :
  Result (core.result.Result table.PublicKey error.Error)
  := do
  let i ← table.PublicKey.BYTES
  let r ← error.check_length bytes i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← node.read_words 4#usize bytes 0#usize
    let a1 ← node.read_words 8#usize bytes table.HALF_BYTES
    ok (core.result.Result.Ok { salt := a, root := a1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      table.PublicKey (core.convert.FromSame error.Error) residual

/-- [table_vrf::table::{table_vrf::table::PublicKey}::to_bytes]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.PublicKey.to_bytes
  (self : table.PublicKey) : Result (Array Std.U8 48#usize) := do
  let bytes := Array.repeat 48#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← lift (Array.to_slice self.salt)
  let s2 ← node.write_words s 0#usize s1
  let bytes1 := to_slice_mut_back s2
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut bytes1)
  let a := self.root
  let s4 ← lift (Array.to_slice a)
  let s5 ← node.write_words s3 table.HALF_BYTES s4
  ok (to_slice_mut_back1 s5)

/-- [table_vrf::table::{table_vrf::table::PublicKey}::verify]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.PublicKey.verify
  (self : table.PublicKey) (slot : types.Slot) (message : Slice Std.U8)
  (proof : table.Proof) :
  Result (core.result.Result types.Output error.Error)
  := do
  let leaf ← hash.leaf self.salt slot proof.secret
  let n ← merkle.Path.climb proof.path slot leaf
  let b ←
    core.cmp.PartialEq.ne.trait_default (node.Node.Insts.CoreCmpPartialEqNode
      core.cmp.PartialEqU32) n self.root
  if b
  then ok (core.result.Result.Err error.Error.InvalidProof)
  else
    let o ← table.PublicKey.output self slot proof.secret message
    ok (core.result.Result.Ok o)

/-- [table_vrf::table::{impl core::clone::Clone for table_vrf::table::Proof}::clone]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.Proof.Insts.CoreCloneClone.clone
  (self : table.Proof) : Result table.Proof := do
  let a ← core.array.CloneArray.clone core.clone.CloneU32 self.secret
  let p ← merkle.Path.Insts.CoreCloneClone.clone self.path
  ok { secret := a, path := p }

/-- Trait implementation: [table_vrf::table::{impl core::clone::Clone for table_vrf::table::Proof}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
def _root_.table_vrf.table.Proof.Insts.CoreCloneClone : core.clone.Clone table.Proof := {
  clone := table.Proof.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::table::{impl core::marker::StructuralPartialEq for table_vrf::table::Proof}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
def _root_.table_vrf.table.Proof.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq table.Proof := {
}

/-- [table_vrf::table::{impl core::cmp::PartialEq<table_vrf::table::Proof> for table_vrf::table::Proof}::eq]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.Proof.Insts.CoreCmpPartialEqProof.eq
  (self : table.Proof) (other : table.Proof) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self.secret
      other.secret
  if b
  then merkle.Path.Insts.CoreCmpPartialEqPath.eq self.path other.path
  else ok false

/-- Trait implementation: [table_vrf::table::{impl core::cmp::PartialEq<table_vrf::table::Proof> for table_vrf::table::Proof}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
impl_def table.Proof.Insts.CoreCmpPartialEqProof : core.cmp.PartialEq
  table.Proof table.Proof := {
  eq := table.Proof.Insts.CoreCmpPartialEqProof.eq
  ne := core.cmp.PartialEq.ne.trait_default
    table.Proof.Insts.CoreCmpPartialEqProof
}

/-- [table_vrf::table::{impl core::cmp::Eq for table_vrf::table::Proof}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.Proof.Insts.CoreCmpEq.assert_fields_are_eq
  (self : table.Proof) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::table::{impl core::cmp::Eq for table_vrf::table::Proof}]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[reducible]
def _root_.table_vrf.table.Proof.Insts.CoreCmpEq : core.cmp.Eq table.Proof := {
  partialEqInst := table.Proof.Insts.CoreCmpPartialEqProof
  assert_fields_are_eq := table.Proof.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::table::{table_vrf::table::Proof}::BYTES]
    Source: 'designs/d-hash/rust/src/table.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.table.Proof.BYTES : Result Std.Usize := do
  let i ← table.HEIGHT * node.NodeU32.BYTES
  table.HALF_BYTES + i

/-- [table_vrf::table::{table_vrf::table::Proof}::from_bytes]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.Proof.from_bytes
  (bytes : Slice Std.U8) :
  Result (core.result.Result table.Proof error.Error)
  := do
  let i ← table.Proof.BYTES
  let r ← error.check_length bytes i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← node.read_words 4#usize bytes 0#usize
    let p ← merkle.Path.read bytes table.HALF_BYTES table.HEIGHT
    ok (core.result.Result.Ok { secret := a, path := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      table.Proof (core.convert.FromSame error.Error) residual

/-- [table_vrf::table::{table_vrf::table::Proof}::to_bytes]:
    Source: 'designs/d-hash/rust/src/table.rs' -/
def _root_.table_vrf.table.Proof.to_bytes
  (self : table.Proof) : Result (Array Std.U8 656#usize) := do
  let bytes := Array.repeat 656#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← lift (Array.to_slice self.secret)
  let s2 ← node.write_words s 0#usize s1
  let bytes1 := to_slice_mut_back s2
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut bytes1)
  let s4 ← merkle.Path.write self.path s3 table.HALF_BYTES
  ok (to_slice_mut_back1 s4)

end table_vrf
