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

/-- [table_vrf::merkle::{table_vrf::merkle::Tree<N>}::new]: loop body 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop_body]
def _root_.table_vrf.merkle.Tree.new_loop.body
  {N : Type} (BranchInst : merkle.Branch N)
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec N))
    (alloc.vec.Vec N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some k =>
    let i ← 2#usize * k
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice N) nodes i
    let i1 ← 2#usize * k
    let i2 ← i1 + 1#usize
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice N) nodes i2
    let parent ← BranchInst.parent t t1
    let nodes1 ← alloc.vec.Vec.push nodes parent
    ok (cont (iter1, nodes1))

/-- [table_vrf::merkle::{table_vrf::merkle::Tree<N>}::new]: loop 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop]
def _root_.table_vrf.merkle.Tree.new_loop
  {N : Type} (BranchInst : merkle.Branch N)
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec N) :
  Result (alloc.vec.Vec N)
  := do
  loop
    (fun (iter1, nodes1) => merkle.Tree.new_loop.body BranchInst iter1 nodes1)
    (iter, nodes)

/-- [table_vrf::merkle::{table_vrf::merkle::Tree<N>}::new]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Tree.new
  {N : Type} (BranchInst : merkle.Branch N) (leaves : alloc.vec.Vec N) :
  Result (merkle.Tree N)
  := do
  let i := alloc.vec.Vec.len leaves
  let parents ← i - 1#usize
  let leaves1 ← alloc.vec.Vec.reserve Global leaves parents
  let nodes ←
    merkle.Tree.new_loop BranchInst { start := 0#usize, «end» := parents }
      leaves1
  ok { nodes }

/-- [table_vrf::merkle::{impl table_vrf::merkle::Branch for table_vrf::node::Node<u32>}::parent]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.node.NodeU32.Insts.Table_vrfMerkleBranch.parent
  (left : node.Node Std.U32) (right : node.Node Std.U32) :
  Result (node.Node Std.U32)
  := do
  hash.parent left right

/-- Trait implementation: [table_vrf::merkle::{impl table_vrf::merkle::Branch for table_vrf::node::Node<u32>}]
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[reducible]
def _root_.table_vrf.node.NodeU32.Insts.Table_vrfMerkleBranch : merkle.Branch (node.Node
  Std.U32) := {
  coremarkerCopyInst := node.Node.Insts.CoreMarkerCopy core.marker.CopyU32
  parent := node.NodeU32.Insts.Table_vrfMerkleBranch.parent
}

/-- [table_vrf::merkle::{table_vrf::merkle::Tree<N>}::root]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Tree.root
  {N : Type} (BranchInst : merkle.Branch N) (self : merkle.Tree N) :
  Result N
  := do
  let i := alloc.vec.Vec.len self.nodes
  let i1 ← i - 1#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice N) self.nodes i1

/-- [table_vrf::merkle::{table_vrf::merkle::Tree<N>}::append_siblings]: loop body 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop_body]
def _root_.table_vrf.merkle.Tree.append_siblings_loop.body
  {N : Type} (v : alloc.vec.Vec N) (root : Std.Usize) (leaves : Std.Usize)
  (siblings : alloc.vec.Vec N) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec N) × Std.Usize) (alloc.vec.Vec N))
  := do
  if «at» < root
  then
    let i ← lift («at» ^^^ 1#usize)
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice N) v i
    let siblings1 ← alloc.vec.Vec.push siblings t
    let i1 ← «at» / 2#usize
    let at1 ← leaves + i1
    ok (cont (siblings1, at1))
  else ok (done siblings)

/-- [table_vrf::merkle::{table_vrf::merkle::Tree<N>}::append_siblings]: loop 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop]
def _root_.table_vrf.merkle.Tree.append_siblings_loop
  {N : Type} (v : alloc.vec.Vec N) (siblings : alloc.vec.Vec N)
  (root : Std.Usize) (leaves : Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec N)
  := do
  loop
    (fun (siblings1, at1) => merkle.Tree.append_siblings_loop.body v root
      leaves siblings1 at1)
    (siblings, «at»)

/-- [table_vrf::merkle::{table_vrf::merkle::Tree<N>}::append_siblings]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Tree.append_siblings
  {N : Type} (BranchInst : merkle.Branch N) (self : merkle.Tree N)
  (leaf : Std.U32) (siblings : alloc.vec.Vec N) :
  Result (alloc.vec.Vec N)
  := do
  let i := alloc.vec.Vec.len self.nodes
  let root ← i - 1#usize
  let i1 ← root / 2#usize
  let leaves ← i1 + 1#usize
  let i2 ← core.num.Usize.ilog2 leaves
  let i3 ← lift (UScalar.cast .Usize i2)
  let siblings1 ← alloc.vec.Vec.reserve Global siblings i3
  let «at» ← lift (UScalar.cast .Usize leaf)
  merkle.Tree.append_siblings_loop self.nodes siblings1 root leaves «at»

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::climb]: loop body 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop_body]
def _root_.table_vrf.merkle.Path.climb_loop.body
  (v : alloc.vec.Vec (node.Node Std.U32))
  (iter : core.ops.range.Range Std.Usize) (node1 : node.Node Std.U32)
  (index : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (node.Node Std.U32) ×
    Std.U32) (node.Node Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done node1)
  | some level =>
    let i ← index % 2#u32
    let node2 ←
      if i = 0#u32
      then
        do
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (node.Node
            Std.U32)) v level
        hash.parent node1 n
      else
        do
        let n ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (node.Node
            Std.U32)) v level
        hash.parent n node1
    let index1 ← index / 2#u32
    ok (cont (iter1, node2, index1))

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::climb]: loop 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop]
def _root_.table_vrf.merkle.Path.climb_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (node.Node Std.U32)) (node1 : node.Node Std.U32)
  (index : Std.U32) :
  Result (node.Node Std.U32)
  := do
  loop
    (fun (iter1, node2, index1) => merkle.Path.climb_loop.body v iter1 node2
      index1)
    (iter, node1, index)

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::climb]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Path.climb
  (self : merkle.Path) (index : Std.U32) (leaf : node.Node Std.U32) :
  Result (node.Node Std.U32)
  := do
  let i := alloc.vec.Vec.len self
  merkle.Path.climb_loop { start := 0#usize, «end» := i } self leaf index

/-- [table_vrf::merkle::{impl core::clone::Clone for table_vrf::merkle::Path}::clone]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Path.Insts.CoreCloneClone.clone
  (self : merkle.Path) : Result merkle.Path := do
  let v ←
    alloc.vec.CloneVec.clone (node.Node.Insts.CoreCloneClone
      core.clone.CloneU32) self
  ok v

/-- [table_vrf::merkle::{impl core::cmp::PartialEq<table_vrf::merkle::Path> for table_vrf::merkle::Path}::eq]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Path.Insts.CoreCmpPartialEqPath.eq
  (self : merkle.Path) (other : merkle.Path) : Result Bool := do
  alloc.vec.partial_eq.PartialEqVec.eq (node.Node.Insts.CoreCmpPartialEqNode
    core.cmp.PartialEqU32) self other

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::read]: loop body 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop_body]
def _root_.table_vrf.merkle.Path.read_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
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
    let i ← node.NodeU32.BYTES * level
    let i1 ← «at» + i
    let a ← node.read_words 8#usize bytes i1
    let siblings1 ← alloc.vec.Vec.push siblings a
    ok (cont (iter1, siblings1))

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::read]: loop 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop]
def _root_.table_vrf.merkle.Path.read_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (siblings : alloc.vec.Vec (node.Node Std.U32)) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  loop
    (fun (iter1, siblings1) => merkle.Path.read_loop.body bytes «at» iter1
      siblings1)
    (iter, siblings)

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::read]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Path.read
  (bytes : Slice Std.U8) («at» : Std.Usize) (height : Std.Usize) :
  Result merkle.Path
  := do
  let siblings := alloc.vec.Vec.with_capacity (node.Node Std.U32) height
  let siblings1 ←
    merkle.Path.read_loop { start := 0#usize, «end» := height } bytes «at»
      siblings
  ok siblings1

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::write]: loop body 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop_body]
def _root_.table_vrf.merkle.Path.write_loop.body
  (v : alloc.vec.Vec (node.Node Std.U32)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some level =>
    let i ← node.NodeU32.BYTES * level
    let i1 ← «at» + i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (node.Node
        Std.U32)) v level
    let s ← lift (Array.to_slice n)
    let bytes1 ← node.write_words bytes i1 s
    ok (cont (iter1, bytes1))

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::write]: loop 0:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[rust_loop]
def _root_.table_vrf.merkle.Path.write_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (node.Node Std.U32)) (bytes : Slice Std.U8)
  («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => merkle.Path.write_loop.body v «at» iter1 bytes1)
    (iter, bytes)

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::write]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Path.write
  (self : merkle.Path) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i := alloc.vec.Vec.len self
  merkle.Path.write_loop { start := 0#usize, «end» := i } self bytes «at»

/-- [table_vrf::merkle::{table_vrf::merkle::Path}::height]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.merkle.Path.height (self : merkle.Path) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self)

/-- [table_vrf::merkle::{impl table_vrf::merkle::Branch for table_vrf::node::Node<table_vrf::node::Lanes>}::parent]:
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
def _root_.table_vrf.node.NodeLanes.Insts.Table_vrfMerkleBranch.parent
  (left : node.Node node.Lanes) (right : node.Node node.Lanes) :
  Result (node.Node node.Lanes)
  := do
  hash.parent_lanes left right

/-- Trait implementation: [table_vrf::merkle::{impl table_vrf::merkle::Branch for table_vrf::node::Node<table_vrf::node::Lanes>}]
    Source: 'designs/d-hash/rust/src/merkle.rs' -/
@[reducible]
def _root_.table_vrf.node.NodeLanes.Insts.Table_vrfMerkleBranch : merkle.Branch (node.Node
  node.Lanes) := {
  coremarkerCopyInst := node.Node.Insts.CoreMarkerCopy
    node.Lanes.Insts.CoreMarkerCopy
  parent := node.NodeLanes.Insts.Table_vrfMerkleBranch.parent
}

end table_vrf
