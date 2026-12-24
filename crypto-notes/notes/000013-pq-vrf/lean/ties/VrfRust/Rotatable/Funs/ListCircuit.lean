-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::find]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.circuit.Builder.find_loop.body
  (v : alloc.vec.Vec list.circuit.Node) (kind : Std.U32) (left : Std.U32)
  (users : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) users
        i
    let i2 ← lift (UScalar.cast .Usize i1)
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v i2
    if node.kind = kind
    then
      if node.left = left
      then
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            users i
        ok (done (some i3))
      else ok (cont iter1)
    else ok (cont iter1)

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::find]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.circuit.Builder.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (kind : Std.U32) (left : Std.U32) (users : alloc.vec.Vec Std.U32) :
  Result (Option Std.U32)
  := do
  loop
    (fun iter1 => list.circuit.Builder.find_loop.body v kind left users iter1)
    iter

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::find]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Builder.find
  (self : list.circuit.Builder) (kind : Std.U32) (left : Std.U32)
  (right : Std.U32) :
  Result (Option Std.U32)
  := do
  let i ← lift (UScalar.cast .Usize right)
  let users ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) self.users i
  let i1 := alloc.vec.Vec.len users
  list.circuit.Builder.find_loop { start := 0#usize, «end» := i1 } self.nodes
    kind left users

/-- [rotatable_vrf::list::circuit::XOR]
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.circuit.XOR : Std.U32 := 2#u32

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::gate]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Builder.gate
  (self : list.circuit.Builder) (kind : Std.U32) (a : Std.U32) (b : Std.U32) :
  Result (Std.U32 × list.circuit.Builder)
  := do
  let (left, right) ← if a < b
                      then ok (a, b)
                      else ok (b, a)
  let o ← list.circuit.Builder.find self kind left right
  match o with
  | none =>
    let i ← lift (UScalar.cast .Usize a)
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) self.nodes i
    let i1 ← lift (UScalar.cast .Usize b)
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) self.nodes i1
    let deeper ← if n.depth < n1.depth
                 then ok n1.depth
                 else ok n.depth
    let i2 := alloc.vec.Vec.len self.nodes
    let wire ← lift (UScalar.cast .U32 i2)
    let i3 ← kind - list.circuit.XOR
    let i4 ← deeper + i3
    let v ←
      alloc.vec.Vec.push self.nodes ({ kind, left, right, depth := i4 } :
        list.circuit.Node)
    let v1 ← alloc.vec.Vec.push self.users (alloc.vec.Vec.new Std.U32)
    let i5 ← lift (UScalar.cast .Usize right)
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) v1 i5
    let v3 ← alloc.vec.Vec.push v2 wire
    let v4 := index_mut_back v3
    ok (wire, { self with nodes := v, users := v4 })
  | some wire => ok (wire, self)

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::xor]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Builder.xor
  (self : list.circuit.Builder) (a : Std.U32) (b : Std.U32) :
  Result (Std.U32 × list.circuit.Builder)
  := do
  list.circuit.Builder.gate self list.circuit.XOR a b

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::not]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Builder.not
  (self : list.circuit.Builder) (a : Std.U32) :
  Result (Std.U32 × list.circuit.Builder)
  := do
  let i ← self.row_bits + self.key_bits
  let one ← lift (UScalar.cast .U32 i)
  list.circuit.Builder.gate self list.circuit.XOR a one

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::add_to]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Builder.add_to
  (self : list.circuit.Builder) (sum : Option Std.U32) (term : Std.U32) :
  Result (Std.U32 × list.circuit.Builder)
  := do
  match sum with
  | none => ok (term, self)
  | some sum1 => list.circuit.Builder.xor self sum1 term

/-- [rotatable_vrf::list::circuit::AND]
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.circuit.AND : Std.U32 := 3#u32

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::and]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Builder.and
  (self : list.circuit.Builder) (a : Std.U32) (b : Std.U32) :
  Result (Std.U32 × list.circuit.Builder)
  := do
  list.circuit.Builder.gate self list.circuit.AND a b

/-- [rotatable_vrf::list::circuit::ROW]
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.circuit.ROW : Std.U32 := 0#u32

/-- [rotatable_vrf::list::circuit::KEY]
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.circuit.KEY : Std.U32 := 1#u32

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Circuit}::digest]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.circuit.Circuit.digest_loop.body
  (v : alloc.vec.Vec list.circuit.Node) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U32 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 4#usize))) (alloc.vec.Vec (Array Std.U32 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some i =>
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v i
    let nodes1 ←
      alloc.vec.Vec.push nodes
        (Array.make 4#usize [ node.kind, node.left, node.right, node.depth ] :
        Array Std.U32 4#usize)
    ok (cont (iter1, nodes1))

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Circuit}::digest]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.circuit.Circuit.digest_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (nodes : alloc.vec.Vec (Array Std.U32 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 4#usize))
  := do
  loop
    (fun (iter1, nodes1) => list.circuit.Circuit.digest_loop.body v iter1
      nodes1)
    (iter, nodes)

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Circuit}::digest]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Circuit.digest
  (self : list.circuit.Circuit) : Result (Array Std.U8 32#usize) := do
  let i := alloc.vec.Vec.len self.nodes
  let nodes := alloc.vec.Vec.with_capacity (Array Std.U32 4#usize) i
  let i1 := alloc.vec.Vec.len self.nodes
  let nodes1 ←
    list.circuit.Circuit.digest_loop { start := 0#usize, «end» := i1 }
      self.nodes nodes
  let s := alloc.vec.Vec.deref nodes1
  let s1 := alloc.vec.Vec.deref self.outputs
  hash.circuit s s1

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::inputs]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.circuit.Builder.inputs_loop.body
  (kind : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : list.circuit.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.circuit.Builder)
    list.circuit.Builder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let v ←
      alloc.vec.Vec.push self.nodes
        ({ kind, left := i1, right := 0#u32, depth := 0#u32 } :
        list.circuit.Node)
    let v1 ← alloc.vec.Vec.push self.users (alloc.vec.Vec.new Std.U32)
    ok (cont (iter1, { self with nodes := v, users := v1 }))

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::inputs]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.circuit.Builder.inputs_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.circuit.Builder)
  (kind : Std.U32) :
  Result list.circuit.Builder
  := do
  loop
    (fun (iter1, self1) => list.circuit.Builder.inputs_loop.body kind iter1
      self1)
    (iter, self)

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::inputs]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.circuit.Builder.inputs
  (self : list.circuit.Builder) (kind : Std.U32) (count : Std.Usize) :
  Result list.circuit.Builder
  := do
  list.circuit.Builder.inputs_loop { start := 0#usize, «end» := count } self
    kind

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::new]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Builder.new
  (row_bits : Std.Usize) (key_bits : Std.Usize) :
  Result list.circuit.Builder
  := do
  let builder ←
    list.circuit.Builder.inputs
      {
        nodes := (alloc.vec.Vec.new list.circuit.Node),
        users := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
        row_bits,
        key_bits
      } list.circuit.ROW row_bits
  let i ← key_bits + 1#usize
  list.circuit.Builder.inputs builder list.circuit.KEY i

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::finish]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.circuit.Builder.finish_loop.body
  (v : alloc.vec.Vec list.circuit.Node) (iter : core.ops.range.Range Std.Usize)
  (layers : alloc.vec.Vec list.circuit.Layer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.circuit.Layer)) (alloc.vec.Vec list.circuit.Layer))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done layers)
  | some wire =>
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v wire
    let depth ← lift (UScalar.cast .Usize node.depth)
    let i := alloc.vec.Vec.len layers
    let layers1 ←
      if depth = i
      then
        alloc.vec.Vec.push layers
          ({
             ands := (alloc.vec.Vec.new Std.U32),
             xors := (alloc.vec.Vec.new Std.U32)
           } : list.circuit.Layer)
      else ok layers
    if node.kind = list.circuit.AND
    then
      let (l, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          list.circuit.Layer) layers1 depth
      let i1 ← lift (UScalar.cast .U32 wire)
      let v1 ← alloc.vec.Vec.push l.ands i1
      let layers2 := index_mut_back { l with ands := v1 }
      ok (cont (iter1, layers2))
    else
      if node.kind = list.circuit.XOR
      then
        let (l, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            list.circuit.Layer) layers1 depth
        let i1 ← lift (UScalar.cast .U32 wire)
        let v1 ← alloc.vec.Vec.push l.xors i1
        let layers2 := index_mut_back { l with xors := v1 }
        ok (cont (iter1, layers2))
      else ok (cont (iter1, layers1))

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::finish]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.circuit.Builder.finish_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (layers : alloc.vec.Vec list.circuit.Layer) :
  Result (alloc.vec.Vec list.circuit.Layer)
  := do
  loop
    (fun (iter1, layers1) => list.circuit.Builder.finish_loop.body v iter1
      layers1)
    (iter, layers)

/-- [rotatable_vrf::list::circuit::{rotatable_vrf::list::circuit::Builder}::finish]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.Builder.finish
  (self : list.circuit.Builder) (outputs : alloc.vec.Vec Std.U32) :
  Result list.circuit.Circuit
  := do
  let i := alloc.vec.Vec.len self.nodes
  let layers ←
    list.circuit.Builder.finish_loop { start := 0#usize, «end» := i }
      self.nodes (alloc.vec.Vec.new list.circuit.Layer)
  ok
    {
      nodes := self.nodes,
      layers,
      row_bits := self.row_bits,
      key_bits := self.key_bits,
      outputs
    }

/-- [rotatable_vrf::list::circuit::wires]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.circuit.wires_loop.body
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some i =>
    let i1 ← start + i
    let i2 ← lift (UScalar.cast .U32 i1)
    let wires1 ← alloc.vec.Vec.push wires i2
    ok (cont (iter1, wires1))

/-- [rotatable_vrf::list::circuit::wires]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.circuit.wires_loop
  (iter : core.ops.range.Range Std.Usize) (start : Std.Usize)
  (wires : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, wires1) => list.circuit.wires_loop.body start iter1 wires1)
    (iter, wires)

/-- [rotatable_vrf::list::circuit::wires]:
    Source: 'designs/d-sys-transparency/rust/src/list/circuit.rs' -/
def _root_.rotatable_vrf.list.circuit.wires
  (start : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let wires := alloc.vec.Vec.with_capacity Std.U32 count
  list.circuit.wires_loop { start := 0#usize, «end» := count } start wires

end rotatable_vrf
