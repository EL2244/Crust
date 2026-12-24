-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.ListMultilinear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::weights::key_part]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.weights.key_part_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R) (i : Std.Usize)
  (weights : Slice arch.poly.Gf128) (key : Slice R)
  (iter : core.ops.range.Range Std.Usize) (sum : R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × R) R)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i1 =>
    let t ← Slice.index_usize key i1
    let i2 ← i + i1
    let g ← Slice.index_usize weights i2
    let t1 ← voleringRingInst.scale t g
    let sum1 ← voleringRingInst.plus sum t1
    ok (cont (iter1, sum1))

/-- [rotatable_vrf::list::weights::key_part]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.weights.key_part_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (weights : Slice arch.poly.Gf128) (key : Slice R) (sum : R) :
  Result R
  := do
  loop
    (fun (iter1, sum1) => list.weights.key_part_loop.body voleringRingInst i
      weights key iter1 sum1)
    (iter, sum)

/-- [rotatable_vrf::list::weights::key_part]:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
def _root_.rotatable_vrf.list.weights.key_part
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (circuit : list.circuit.Circuit) (weights : Slice arch.poly.Gf128)
  (key : Slice R) :
  Result R
  := do
  let i ← circuit.row_bits + circuit.key_bits
  let g ← Slice.index_usize weights i
  let sum ← voleringRingInst.constant g
  list.weights.key_part_loop voleringRingInst
    { start := 0#usize, «end» := circuit.key_bits } circuit.row_bits weights
    key sum

/-- [rotatable_vrf::list::weights::add]:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
def _root_.rotatable_vrf.list.weights.add
  (weights : Slice arch.poly.Gf128) (wire : Std.U32) (weight : arch.poly.Gf128)
  :
  Result (Slice arch.poly.Gf128)
  := do
  let i ← lift (UScalar.cast .Usize wire)
  let g ← Slice.index_usize weights i
  let g1 ← arch.poly.Gf128.add g weight
  let i1 ← lift (UScalar.cast .Usize wire)
  Slice.update weights i1 g1

/-- [rotatable_vrf::list::weights::add_operands]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.weights.add_operands_loop.body
  (v : alloc.vec.Vec list.circuit.Node) (gate_weights : Slice arch.poly.Gf128)
  (lambda : arch.poly.Gf128) (mu : arch.poly.Gf128)
  (ands : alloc.vec.Vec Std.U32) (eq : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (weights : Slice arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    arch.poly.Gf128)) (Slice arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) ands
        i
    let i2 ← lift (UScalar.cast .Usize i1)
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v i2
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq i
    let g1 ← arch.poly.Gf128.mul lambda g
    let g2 ← Slice.index_usize gate_weights i
    let g3 ← arch.poly.Gf128.mul g1 g2
    let weights1 ← list.weights.add weights node.left g3
    let g4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq i
    let g5 ← arch.poly.Gf128.mul mu g4
    let weights2 ← list.weights.add weights1 node.right g5
    ok (cont (iter1, weights2))

/-- [rotatable_vrf::list::weights::add_operands]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.weights.add_operands_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (weights : Slice arch.poly.Gf128) (gate_weights : Slice arch.poly.Gf128)
  (lambda : arch.poly.Gf128) (mu : arch.poly.Gf128)
  (ands : alloc.vec.Vec Std.U32) (eq : alloc.vec.Vec arch.poly.Gf128) :
  Result (Slice arch.poly.Gf128)
  := do
  loop
    (fun (iter1, weights1) => list.weights.add_operands_loop.body v
      gate_weights lambda mu ands eq iter1 weights1)
    (iter, weights)

/-- [rotatable_vrf::list::weights::add_operands]:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
def _root_.rotatable_vrf.list.weights.add_operands
  (circuit : list.circuit.Circuit) (depth : Std.Usize)
  (weights : Slice arch.poly.Gf128) (gate_weights : Slice arch.poly.Gf128)
  (gate_point : Slice arch.poly.Gf128) (lambda : arch.poly.Gf128)
  (mu : arch.poly.Gf128) :
  Result (Slice arch.poly.Gf128)
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      list.circuit.Layer) circuit.layers depth
  let eq ← list.multilinear.eq_table gate_point
  let i := alloc.vec.Vec.len l.ands
  list.weights.add_operands_loop { start := 0#usize, «end» := i } circuit.nodes
    weights gate_weights lambda mu l.ands eq

/-- [rotatable_vrf::list::weights::take]:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
def _root_.rotatable_vrf.list.weights.take
  (weights : Slice arch.poly.Gf128) (wire : Std.U32) :
  Result (arch.poly.Gf128 × (Slice arch.poly.Gf128))
  := do
  let i ← lift (UScalar.cast .Usize wire)
  let weight ← Slice.index_usize weights i
  let g ← field.gf128.Gf128.zero
  let i1 ← lift (UScalar.cast .Usize wire)
  let weights1 ← Slice.update weights i1 g
  ok (weight, weights1)

/-- [rotatable_vrf::list::weights::take_layer]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.weights.take_layer_loop0.body
  (v : alloc.vec.Vec list.circuit.Node) (v1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (weights : Slice arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    arch.poly.Gf128)) (Slice arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let i1 := alloc.vec.Vec.len v1
    let i2 ← i1 - 1#usize
    let i3 ← i2 - i
    let wire ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i3
    let i4 ← lift (UScalar.cast .Usize wire)
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v i4
    let (weight, weights1) ← list.weights.take weights wire
    let weights2 ← list.weights.add weights1 node.left weight
    let weights3 ← list.weights.add weights2 node.right weight
    ok (cont (iter1, weights3))

/-- [rotatable_vrf::list::weights::take_layer]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.weights.take_layer_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (weights : Slice arch.poly.Gf128) (v1 : alloc.vec.Vec Std.U32) :
  Result (Slice arch.poly.Gf128)
  := do
  loop
    (fun (iter1, weights1) => list.weights.take_layer_loop0.body v v1 iter1
      weights1)
    (iter, weights)

/-- [rotatable_vrf::list::weights::take_layer]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.weights.take_layer_loop1.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (weights : Slice arch.poly.Gf128)
  (gate_weights : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128)) ((alloc.vec.Vec
    arch.poly.Gf128) × (Slice arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (gate_weights, weights))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let (g, weights1) ← list.weights.take weights i1
    let gate_weights1 ← alloc.vec.Vec.push gate_weights g
    ok (cont (iter1, weights1, gate_weights1))

/-- [rotatable_vrf::list::weights::take_layer]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.weights.take_layer_loop1
  (iter : core.ops.range.Range Std.Usize) (weights : Slice arch.poly.Gf128)
  (v : alloc.vec.Vec Std.U32) (gate_weights : alloc.vec.Vec arch.poly.Gf128) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × (Slice arch.poly.Gf128))
  := do
  loop
    (fun (iter1, weights1, gate_weights1) => list.weights.take_layer_loop1.body
      v iter1 weights1 gate_weights1)
    (iter, weights, gate_weights)

/-- [rotatable_vrf::list::weights::take_layer]:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
def _root_.rotatable_vrf.list.weights.take_layer
  (circuit : list.circuit.Circuit) (depth : Std.Usize)
  (weights : Slice arch.poly.Gf128) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × (Slice arch.poly.Gf128))
  := do
  let layer ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      list.circuit.Layer) circuit.layers depth
  let i := alloc.vec.Vec.len layer.xors
  let weights1 ←
    list.weights.take_layer_loop0 { start := 0#usize, «end» := i }
      circuit.nodes weights layer.xors
  let i1 := alloc.vec.Vec.len layer.ands
  let gate_weights := alloc.vec.Vec.with_capacity arch.poly.Gf128 i1
  let i2 := alloc.vec.Vec.len layer.ands
  list.weights.take_layer_loop1 { start := 0#usize, «end» := i2 } weights1
    layer.ands gate_weights

/-- [rotatable_vrf::list::weights::on_outputs]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.weights.on_outputs_loop.body
  (v : alloc.vec.Vec Std.U32) (challenges : Slice arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weights)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let g ← Slice.index_usize challenges i
    let s1 ← list.weights.add s i1 g
    let weights1 := deref_mut_back s1
    ok (cont (iter1, weights1))

/-- [rotatable_vrf::list::weights::on_outputs]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.weights.on_outputs_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (challenges : Slice arch.poly.Gf128)
  (weights : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, weights1) => list.weights.on_outputs_loop.body v challenges
      iter1 weights1)
    (iter, weights)

/-- [rotatable_vrf::list::weights::on_outputs]:
    Source: 'designs/d-sys-transparency/rust/src/list/weights.rs' -/
def _root_.rotatable_vrf.list.weights.on_outputs
  (circuit : list.circuit.Circuit) (challenges : Slice arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let g ← field.gf128.Gf128.zero
  let i := alloc.vec.Vec.len circuit.nodes
  let weights ← alloc.vec.from_elem arch.poly.Gf128.Insts.CoreCloneClone g i
  let i1 := alloc.vec.Vec.len circuit.outputs
  list.weights.on_outputs_loop { start := 0#usize, «end» := i1 }
    circuit.outputs challenges weights

end rotatable_vrf
