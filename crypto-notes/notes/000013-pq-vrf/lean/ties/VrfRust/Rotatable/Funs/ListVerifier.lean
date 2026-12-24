-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.ListMultilinear
import VrfRust.Rotatable.Funs.ListRows
import VrfRust.Rotatable.Funs.ListWeights
import VrfRust.Rotatable.Funs.VoleChannel
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::verifier::gate_rounds]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.verifier.gate_rounds_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (prover : vole.channel.Receiver R)
  (product : R) (point : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (vole.channel.Receiver R) × R × (alloc.vec.Vec arch.poly.Gf128))
    ((vole.channel.Receiver R) × R × (alloc.vec.Vec arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (prover, product, point))
  | some _ =>
    let ((c0, c2, t), prover1) ←
      vole.channel.Receiver.receive_two voleringRingInst prover
    let c1 ← voleringRingInst.plus product c2
    let t1 ← voleringRingInst.scale c2 t
    let t2 ← voleringRingInst.plus c1 t1
    let t3 ← voleringRingInst.scale t2 t
    let product1 ← voleringRingInst.plus c0 t3
    let point1 ← alloc.vec.Vec.push point t
    ok (cont (iter1, prover1, product1, point1))

/-- [rotatable_vrf::list::verifier::gate_rounds]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.verifier.gate_rounds_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (prover : vole.channel.Receiver R)
  (product : R) (point : alloc.vec.Vec arch.poly.Gf128) :
  Result ((vole.channel.Receiver R) × R × (alloc.vec.Vec arch.poly.Gf128))
  := do
  loop
    (fun (iter1, prover1, product1, point1) =>
      list.verifier.gate_rounds_loop.body voleringRingInst iter1 prover1
      product1 point1)
    (iter, prover, product, point)

/-- [rotatable_vrf::list::verifier::gate_rounds]:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
def _root_.rotatable_vrf.list.verifier.gate_rounds
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (prover : vole.channel.Receiver R) (count : Std.Usize) (product : R) :
  Result (((alloc.vec.Vec arch.poly.Gf128) × R) × (vole.channel.Receiver R))
  := do
  let point := alloc.vec.Vec.with_capacity arch.poly.Gf128 count
  let (prover1, product1, point1) ←
    list.verifier.gate_rounds_loop voleringRingInst
      { start := 0#usize, «end» := count } prover product point
  ok ((point1, product1), prover1)

/-- [rotatable_vrf::list::verifier::row_rounds]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.verifier.row_rounds_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (prover : vole.channel.Receiver R)
  (point : Slice arch.poly.Gf128) (claim : R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (vole.channel.Receiver R) × (Slice arch.poly.Gf128) × R) (R ×
    (vole.channel.Receiver R) × (Slice arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (claim, prover, point))
  | some i =>
    let ((c1, c2, t), prover1) ←
      vole.channel.Receiver.receive_two voleringRingInst prover
    let t1 ← voleringRingInst.plus c1 c2
    let g ← Slice.index_usize point i
    let t2 ← voleringRingInst.scale t1 g
    let c0 ← voleringRingInst.plus claim t2
    let t3 ← voleringRingInst.scale c2 t
    let t4 ← voleringRingInst.plus c1 t3
    let t5 ← voleringRingInst.scale t4 t
    let claim1 ← voleringRingInst.plus c0 t5
    let s ← Slice.update point i t
    ok (cont (iter1, prover1, s, claim1))

/-- [rotatable_vrf::list::verifier::row_rounds]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.verifier.row_rounds_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (prover : vole.channel.Receiver R)
  (point : Slice arch.poly.Gf128) (claim : R) :
  Result (R × (vole.channel.Receiver R) × (Slice arch.poly.Gf128))
  := do
  loop
    (fun (iter1, prover1, point1, claim1) => list.verifier.row_rounds_loop.body
      voleringRingInst iter1 prover1 point1 claim1)
    (iter, prover, point, claim)

/-- [rotatable_vrf::list::verifier::row_rounds]:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
def _root_.rotatable_vrf.list.verifier.row_rounds
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (prover : vole.channel.Receiver R) (point : Slice arch.poly.Gf128)
  (claim : R) :
  Result (R × (vole.channel.Receiver R) × (Slice arch.poly.Gf128))
  := do
  let i := Slice.len point
  list.verifier.row_rounds_loop voleringRingInst
    { start := 0#usize, «end» := i } prover point claim

/-- [rotatable_vrf::list::verifier::challenges]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.verifier.challenges_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (prover : vole.channel.Receiver R)
  (challenges : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (vole.channel.Receiver R) × (alloc.vec.Vec arch.poly.Gf128))
    ((alloc.vec.Vec arch.poly.Gf128) × (vole.channel.Receiver R)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (challenges, prover))
  | some _ =>
    let (g, prover1) ← vole.channel.Receiver.challenge voleringRingInst prover
    let challenges1 ← alloc.vec.Vec.push challenges g
    ok (cont (iter1, prover1, challenges1))

/-- [rotatable_vrf::list::verifier::challenges]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.verifier.challenges_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (prover : vole.channel.Receiver R)
  (challenges : alloc.vec.Vec arch.poly.Gf128) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × (vole.channel.Receiver R))
  := do
  loop
    (fun (iter1, prover1, challenges1) => list.verifier.challenges_loop.body
      voleringRingInst iter1 prover1 challenges1)
    (iter, prover, challenges)

/-- [rotatable_vrf::list::verifier::challenges]:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
def _root_.rotatable_vrf.list.verifier.challenges
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (prover : vole.channel.Receiver R) (count : Std.Usize) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × (vole.channel.Receiver R))
  := do
  let challenges := alloc.vec.Vec.with_capacity arch.poly.Gf128 count
  list.verifier.challenges_loop voleringRingInst
    { start := 0#usize, «end» := count } prover challenges

/-- [rotatable_vrf::list::verifier::constraints]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.verifier.constraints_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (v : alloc.vec.Vec list.circuit.Node) (v1 : alloc.vec.Vec list.circuit.Layer)
  (i : Std.Usize) (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (prover : vole.channel.Receiver R)
  (out : alloc.vec.Vec R) (point : alloc.vec.Vec arch.poly.Gf128)
  (weights : alloc.vec.Vec arch.poly.Gf128) (claim : R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (vole.channel.Receiver R) × (alloc.vec.Vec R) × (alloc.vec.Vec
    arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128) × R)
    ((vole.channel.Receiver R) × (alloc.vec.Vec R) × (alloc.vec.Vec
    arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128) × R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (prover, out, point, weights, claim))
  | some i2 =>
    let i3 := alloc.vec.Vec.len v1
    let depth ← i3 - i2
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weights)
    let (gate_weights, s1) ←
      list.weights.take_layer
        {
          nodes := v,
          layers := v1,
          row_bits := i,
          key_bits := i1,
          outputs := v2
        } depth s
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut point)
    let (claim1, prover1, s3) ←
      list.verifier.row_rounds voleringRingInst prover s2 claim
    let ((product, _), prover2) ←
      vole.channel.Receiver.receive_one voleringRingInst prover1
    let claim2 ← voleringRingInst.plus claim1 product
    let i4 := alloc.vec.Vec.len gate_weights
    let i5 ← list.multilinear.variables i4
    let ((gate_point, last), prover3) ←
      list.verifier.gate_rounds voleringRingInst prover2 i5 product
    let ((a, b, lambda), prover4) ←
      vole.channel.Receiver.receive_two voleringRingInst prover3
    let (mu, prover5) ←
      vole.channel.Receiver.challenge voleringRingInst prover4
    let t ← voleringRingInst.times a b
    let t1 ← voleringRingInst.plus t last
    let out1 ← alloc.vec.Vec.push out t1
    let t2 ← voleringRingInst.scale a lambda
    let t3 ← voleringRingInst.plus claim2 t2
    let t4 ← voleringRingInst.scale b mu
    let claim3 ← voleringRingInst.plus t3 t4
    let weights1 := deref_mut_back s1
    let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut weights1)
    let s5 := alloc.vec.Vec.deref gate_weights
    let s6 := alloc.vec.Vec.deref gate_point
    let s7 ←
      list.weights.add_operands
        {
          nodes := v,
          layers := v1,
          row_bits := i,
          key_bits := i1,
          outputs := v2
        } depth s4 s5 s6 lambda mu
    let weights2 := deref_mut_back2 s7
    let point1 := deref_mut_back1 s3
    ok (cont (iter1, prover5, out1, point1, weights2, claim3))

/-- [rotatable_vrf::list::verifier::constraints]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.verifier.constraints_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (v1 : alloc.vec.Vec list.circuit.Layer) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.U32) (prover : vole.channel.Receiver R)
  (out : alloc.vec.Vec R) (point : alloc.vec.Vec arch.poly.Gf128)
  (weights : alloc.vec.Vec arch.poly.Gf128) (claim : R) :
  Result ((vole.channel.Receiver R) × (alloc.vec.Vec R) × (alloc.vec.Vec
    arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128) × R)
  := do
  loop
    (fun (iter1, prover1, out1, point1, weights1, claim1) =>
      list.verifier.constraints_loop.body voleringRingInst v v1 i i1 v2 iter1
      prover1 out1 point1 weights1 claim1)
    (iter, prover, out, point, weights, claim)

/-- [rotatable_vrf::list::verifier::constraints]:
    Source: 'designs/d-sys-transparency/rust/src/list/verifier.rs' -/
def _root_.rotatable_vrf.list.verifier.constraints
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (circuit : list.circuit.Circuit) (rows : list.rows.Rows) (key : Slice R)
  (prover : vole.channel.Receiver R) (out : alloc.vec.Vec R) :
  Result ((vole.channel.Receiver R) × (alloc.vec.Vec R))
  := do
  let i ← list.rows.Rows.impl.log_len rows
  let (point, prover1) ← list.verifier.challenges voleringRingInst prover i
  let i1 := alloc.vec.Vec.len circuit.outputs
  let (v, prover2) ← list.verifier.challenges voleringRingInst prover1 i1
  let s := alloc.vec.Vec.deref v
  let weights ← list.weights.on_outputs circuit s
  let g ← field.gf128.Gf128.zero
  let claim ← voleringRingInst.constant g
  let i2 := alloc.vec.Vec.len circuit.layers
  let (prover3, out1, point1, weights1, claim1) ←
    list.verifier.constraints_loop voleringRingInst
      { start := 1#usize, «end» := i2 } circuit.nodes circuit.layers
      circuit.row_bits circuit.key_bits circuit.outputs prover2 out point
      weights claim
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weights1)
  let (_, s2) ← list.weights.take_layer circuit 0#usize s1
  let weights2 := deref_mut_back s2
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      arch.poly.Gf128) weights2 { «end» := circuit.row_bits }
  let s4 := alloc.vec.Vec.deref point1
  let row_part ← list.rows.Rows.evaluate rows s3 s4
  let s5 := alloc.vec.Vec.deref weights2
  let key_part ← list.weights.key_part voleringRingInst circuit s5 key
  let t ← voleringRingInst.constant row_part
  let t1 ← voleringRingInst.plus claim1 t
  let t2 ← voleringRingInst.plus t1 key_part
  let out2 ← alloc.vec.Vec.push out1 t2
  ok (prover3, out2)

end rotatable_vrf
