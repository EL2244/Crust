-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::node::{impl core::clone::Clone for table_vrf::node::Node<W>}::clone]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.Node.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W) (self : node.Node W) :
  Result (node.Node W)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [table_vrf::node::{impl core::clone::Clone for table_vrf::node::Node<W>}]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf.node.Node.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (node.Node W) := {
  clone := node.Node.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [table_vrf::node::{impl core::marker::Copy for table_vrf::node::Node<W>}]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf.node.Node.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (node.Node W) := {
  cloneInst := node.Node.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::lane]: loop body 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop_body]
def _root_.table_vrf.node.NodeLanes.lane_loop.body
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : node.Node node.Lanes) (words : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (node.Node
    node.Lanes) × (Array Std.U32 8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let l ← Array.index_usize self i
    let i1 ← Array.index_usize l lane
    let a ← Array.update words i i1
    ok (cont (iter1, self, a))

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::lane]: loop 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop]
def _root_.table_vrf.node.NodeLanes.lane_loop
  (iter : core.ops.range.Range Std.Usize) (self : node.Node node.Lanes)
  (lane : Std.Usize) (words : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, self1, words1) => node.NodeLanes.lane_loop.body lane iter1
      self1 words1)
    (iter, self, words)

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::lane]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.NodeLanes.lane
  (self : node.Node node.Lanes) (lane : Std.Usize) :
  Result (node.Node Std.U32)
  := do
  let words := Array.repeat 8#usize 0#u32
  let words1 ←
    node.NodeLanes.lane_loop { start := 0#usize, «end» := 8#usize } self lane
      words
  ok words1

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::append_lanes]: loop body 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop_body]
def _root_.table_vrf.node.NodeLanes.append_lanes_loop.body
  (self : node.Node node.Lanes) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (node.Node Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (node.Node Std.U32))) (alloc.vec.Vec (node.Node Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some lane =>
    let n ← node.NodeLanes.lane self lane
    let nodes1 ← alloc.vec.Vec.push nodes n
    ok (cont (iter1, nodes1))

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::append_lanes]: loop 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop]
def _root_.table_vrf.node.NodeLanes.append_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (self : node.Node node.Lanes)
  (nodes : alloc.vec.Vec (node.Node Std.U32)) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  loop
    (fun (iter1, nodes1) => node.NodeLanes.append_lanes_loop.body self iter1
      nodes1)
    (iter, nodes)

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::append_lanes]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf.node.NodeLanes.append_lanes
  (self : node.Node node.Lanes) (count : Std.Usize)
  (nodes : alloc.vec.Vec (node.Node Std.U32)) :
  Result (alloc.vec.Vec (node.Node Std.U32))
  := do
  node.NodeLanes.append_lanes_loop { start := 0#usize, «end» := count } self
    nodes

/-- [table_vrf::node::LANES]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[global_simps, irreducible] def _root_.table_vrf.node.LANES : Std.Usize := 16#usize

/-- [table_vrf::node::{table_vrf::node::Lanes}::counting]: loop body 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop_body]
def _root_.table_vrf.node.Lanes.counting_loop.body
  (first : Std.U32) (stride : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some lane =>
    let i ← lift (UScalar.cast .U32 lane)
    let i1 ← i * stride
    let i2 ← first + i1
    let a ← Array.update words lane i2
    ok (cont (iter1, a))

/-- [table_vrf::node::{table_vrf::node::Lanes}::counting]: loop 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop]
def _root_.table_vrf.node.Lanes.counting_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.U32) (stride : Std.U32)
  (words : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, words1) => node.Lanes.counting_loop.body first stride iter1
      words1)
    (iter, words)

/-- [table_vrf::node::{table_vrf::node::Lanes}::counting]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.Lanes.counting
  (first : Std.U32) (stride : Std.U32) : Result node.Lanes := do
  let words := Array.repeat 16#usize 0#u32
  let words1 ←
    node.Lanes.counting_loop { start := 0#usize, «end» := node.LANES } first
      stride words
  ok words1

/-- [table_vrf::node::{impl core::cmp::PartialEq<table_vrf::node::Node<W>> for table_vrf::node::Node<W>}::eq]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.Node.Insts.CoreCmpPartialEqNode.eq
  {W : Type} (corecmpPartialEqInst : core.cmp.PartialEq W W)
  (self : node.Node W) (other : node.Node W) :
  Result Bool
  := do
  core.array.equality.PartialEqArray.eq corecmpPartialEqInst self other

/-- [table_vrf::node::{table_vrf::node::Node<u32>}::BYTES]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[global_simps, irreducible] def _root_.table_vrf.node.NodeU32.BYTES : Std.Usize := 32#usize

/-- [table_vrf::node::read_word]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.read_word
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U32 := do
  let i ← Slice.index_usize bytes «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize bytes i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize bytes i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize bytes i5
  ok (core.num.U32.from_be_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))

/-- [table_vrf::node::read_words]: loop body 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop_body]
def _root_.table_vrf.node.read_words_loop.body
  {N : Std.Usize} (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U32 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32 N))
    (Array Std.U32 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← 4#usize * i
    let i2 ← «at» + i1
    let i3 ← node.read_word bytes i2
    let a ← Array.update words i i3
    ok (cont (iter1, a))

/-- [table_vrf::node::read_words]: loop 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop]
def _root_.table_vrf.node.read_words_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) («at» : Std.Usize) (words : Array Std.U32 N) :
  Result (Array Std.U32 N)
  := do
  loop
    (fun (iter1, words1) => node.read_words_loop.body bytes «at» iter1 words1)
    (iter, words)

/-- [table_vrf::node::read_words]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.read_words
  (N : Std.Usize) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U32 N)
  := do
  let words := Array.repeat N 0#u32
  node.read_words_loop { start := 0#usize, «end» := N } bytes «at» words

/-- [table_vrf::node::write_words]: loop body 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop_body]
def _root_.table_vrf.node.write_words_loop.body
  («at» : Std.Usize) (words : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Slice.index_usize words i
    let word ← lift (core.num.U32.to_be_bytes i1)
    let i2 ← Array.index_usize word 0#usize
    let i3 ← 4#usize * i
    let i4 ← «at» + i3
    let bytes1 ← Slice.update bytes i4 i2
    let i5 ← Array.index_usize word 1#usize
    let i6 ← 4#usize * i
    let i7 ← «at» + i6
    let i8 ← i7 + 1#usize
    let bytes2 ← Slice.update bytes1 i8 i5
    let i9 ← Array.index_usize word 2#usize
    let i10 ← 4#usize * i
    let i11 ← «at» + i10
    let i12 ← i11 + 2#usize
    let bytes3 ← Slice.update bytes2 i12 i9
    let i13 ← Array.index_usize word 3#usize
    let i14 ← 4#usize * i
    let i15 ← «at» + i14
    let i16 ← i15 + 3#usize
    let s ← Slice.update bytes3 i16 i13
    ok (cont (iter1, s))

/-- [table_vrf::node::write_words]: loop 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop]
def _root_.table_vrf.node.write_words_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (words : Slice Std.U32) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => node.write_words_loop.body «at» words iter1 bytes1)
    (iter, bytes)

/-- [table_vrf::node::write_words]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.write_words
  (bytes : Slice Std.U8) («at» : Std.Usize) (words : Slice Std.U32) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len words
  node.write_words_loop { start := 0#usize, «end» := i } bytes «at» words

/-- [table_vrf::node::{table_vrf::node::Node<u32>}::to_bytes]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.NodeU32.to_bytes
  (self : node.Node Std.U32) : Result (Array Std.U8 32#usize) := do
  let bytes := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← lift (Array.to_slice self)
  let s2 ← node.write_words s 0#usize s1
  ok (to_slice_mut_back s2)

/-- Trait implementation: [table_vrf::node::{impl core::cmp::PartialEq<table_vrf::node::Node<W>> for table_vrf::node::Node<W>}]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
impl_def node.Node.Insts.CoreCmpPartialEqNode {W : Type} (corecmpPartialEqInst
  : core.cmp.PartialEq W W) : core.cmp.PartialEq (node.Node W) (node.Node W)
  := {
  eq := node.Node.Insts.CoreCmpPartialEqNode.eq corecmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default
    (node.Node.Insts.CoreCmpPartialEqNode corecmpPartialEqInst)
}

/-- [table_vrf::node::{table_vrf::node::Node<u32>}::from_bytes]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.NodeU32.from_bytes
  (bytes : Array Std.U8 32#usize) : Result (node.Node Std.U32) := do
  let s ← lift (Array.to_slice bytes)
  let a ← node.read_words 8#usize s 0#usize
  ok a

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::set_lane]: loop body 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop_body]
def _root_.table_vrf.node.NodeLanes.set_lane_loop.body
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : node.Node node.Lanes) (node1 : node.Node Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (node.Node
    node.Lanes) × (node.Node Std.U32)) (node.Node node.Lanes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize node1 i
    let (l, index_mut_back) ← Array.index_mut_usize self i
    let a ← Array.update l lane i1
    let a1 := index_mut_back a
    ok (cont (iter1, a1, node1))

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::set_lane]: loop 0:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[rust_loop]
def _root_.table_vrf.node.NodeLanes.set_lane_loop
  (iter : core.ops.range.Range Std.Usize) (self : node.Node node.Lanes)
  (lane : Std.Usize) (node1 : node.Node Std.U32) :
  Result (node.Node node.Lanes)
  := do
  loop
    (fun (iter1, self1, node2) => node.NodeLanes.set_lane_loop.body lane iter1
      self1 node2)
    (iter, self, node1)

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::set_lane]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf.node.NodeLanes.set_lane
  (self : node.Node node.Lanes) (lane : Std.Usize) (node1 : node.Node Std.U32)
  :
  Result (node.Node node.Lanes)
  := do
  node.NodeLanes.set_lane_loop { start := 0#usize, «end» := 8#usize } self lane
    node1

/-- [table_vrf::node::{impl core::clone::Clone for table_vrf::node::Lanes}::clone]:
    Source: 'designs/d-hash/rust/src/node.rs' -/
def _root_.table_vrf.node.Lanes.Insts.CoreCloneClone.clone
  (self : node.Lanes) : Result node.Lanes := do
  ok self

/-- Trait implementation: [table_vrf::node::{impl core::clone::Clone for table_vrf::node::Lanes}]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf.node.Lanes.Insts.CoreCloneClone : core.clone.Clone node.Lanes := {
  clone := node.Lanes.Insts.CoreCloneClone.clone
}

/-- [table_vrf::node::{table_vrf::node::Node<table_vrf::node::Lanes>}::ZERO]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.node.NodeLanes.ZERO : node.Node node.Lanes :=
  let a := Array.repeat 16#usize 0#u32
  let a1 := Array.repeat 8#usize a
  a1

/-- Trait implementation: [table_vrf::node::{impl core::marker::Copy for table_vrf::node::Lanes}]
    Source: 'designs/d-hash/rust/src/node.rs' -/
@[reducible]
def _root_.table_vrf.node.Lanes.Insts.CoreMarkerCopy : core.marker.Copy node.Lanes := {
  cloneInst := node.Lanes.Insts.CoreCloneClone
}

end table_vrf
