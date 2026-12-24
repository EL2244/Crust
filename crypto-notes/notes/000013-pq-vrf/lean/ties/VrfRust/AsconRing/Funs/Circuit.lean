-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.BackendMod
import VrfRust.AsconRing.Funs.Function
import VrfRust.AsconRing.Funs.Params
import VrfRust.AsconRing.Funs.PrimitivesBits
import VrfRust.AsconRing.Funs.PrimitivesField
import VrfRust.AsconRing.Funs.Ring
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::circuit::STATE_BITS]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.STATE_BITS : Std.Usize := 320#usize

/-- [ascon_ring_vrf::circuit::K2]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.K2 : Std.Usize := 64#usize

/-- [ascon_ring_vrf::circuit::K3]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.K3 : Std.Usize := 128#usize

/-- [ascon_ring_vrf::circuit::K1_AND_K2]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.K1_AND_K2 : Std.Usize := 160#usize

/-- [ascon_ring_vrf::circuit::INPUT_6]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.INPUT_6 : Std.Usize := 224#usize

/-- [ascon_ring_vrf::circuit::KEY_6]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.KEY_6 : Std.Usize := 544#usize

/-- [ascon_ring_vrf::circuit::KEY_11]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.KEY_11 : Std.Usize := 864#usize

/-- [ascon_ring_vrf::circuit::SELECTOR]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.SELECTOR : Std.Usize := 1184#usize

/-- [ascon_ring_vrf::circuit::GAPS]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.GAPS : Std.Usize := 64#usize

/-- [ascon_ring_vrf::circuit::ONE_HOT]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.ONE_HOT : Std.Usize := 1344#usize

/-- [ascon_ring_vrf::circuit::PACKED_KEY]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.PACKED_KEY : Std.Usize := 1346#usize

/-- [ascon_ring_vrf::circuit::BOOLEAN]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.circuit.BOOLEAN : Std.Usize := 1349#usize

/-- [ascon_ring_vrf::circuit::put_state]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.put_state_loop.body
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : primitives.bits.Bits 19#usize)
  (state : vrf_primitives.ascon.State Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (primitives.bits.Bits
    19#usize) × (vrf_primitives.ascon.State Std.U64)) (primitives.bits.Bits
    19#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← start + i1
    let i3 ← Array.index_usize state i
    let bits1 ← primitives.bits.Bits.put bits i2 64#usize i3
    ok (cont (iter1, bits1, state))

/-- [ascon_ring_vrf::circuit::put_state]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.put_state_loop
  (iter : core.ops.range.Range Std.Usize)
  (bits : primitives.bits.Bits 19#usize) (start : Std.Usize)
  (state : vrf_primitives.ascon.State Std.U64) :
  Result (primitives.bits.Bits 19#usize)
  := do
  loop
    (fun (iter1, bits1, state1) => circuit.put_state_loop.body start iter1
      bits1 state1)
    (iter, bits, state)

/-- [ascon_ring_vrf::circuit::put_state]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.circuit.put_state
  (bits : primitives.bits.Bits 19#usize) (start : Std.Usize)
  (state : vrf_primitives.ascon.State Std.U64) :
  Result (primitives.bits.Bits 19#usize)
  := do
  circuit.put_state_loop { start := 0#usize, «end» := 5#usize } bits start
    state

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::Witness}::new]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.Witness.new
  (key : function.Key Std.U64) (input : Slice Std.U8) (selector : Std.U64) :
  Result circuit.Witness
  := do
  let a ← oracle.input_point input
  let s ← function.Key.start vrf_primitives.U64.Insts.Vrf_primitivesAsconLane key a
  let input_6 ←
    vrf_primitives.ascon.State.forwards vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s
      0#usize 6#usize
  let a1 ← oracle.key_point
  let s1 ← function.Key.start vrf_primitives.U64.Insts.Vrf_primitivesAsconLane key a1
  let key_6 ←
    vrf_primitives.ascon.State.forwards vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s1
      0#usize 6#usize
  let key_11 ←
    vrf_primitives.ascon.State.forwards vrf_primitives.U64.Insts.Vrf_primitivesAsconLane key_6
      6#usize 11#usize
  let bits ← primitives.bits.Bits.zero 19#usize
  let bits1 ← primitives.bits.Bits.put bits 0#usize 64#usize key.k1
  let bits2 ← primitives.bits.Bits.put bits1 circuit.K2 64#usize key.k2
  let bits3 ← primitives.bits.Bits.put bits2 circuit.K3 32#usize key.k3
  let i ← lift (key.k1 &&& key.k2)
  let bits4 ← primitives.bits.Bits.put bits3 circuit.K1_AND_K2 64#usize i
  let bits5 ← circuit.put_state bits4 circuit.INPUT_6 input_6
  let bits6 ← circuit.put_state bits5 circuit.KEY_6 key_6
  let bits7 ← circuit.put_state bits6 circuit.KEY_11 key_11
  let bits8 ←
    primitives.bits.Bits.put bits7 circuit.SELECTOR params.SELECTOR_BITS
      selector
  ok bits8

/-- [ascon_ring_vrf::circuit::layer]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.layer
  (inverse : Bool) («public» : vrf_primitives.ascon.State Std.U64)
  (k1 : Std.U64) (k2 : Std.U64) (k3 : Std.U64) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  if inverse
  then
    let s ←
      function.Key.output_lanes vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
        { k1, k2, k3 }
    let state ←
      vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane «public»
        s
    vrf_primitives.ascon.State.inverse_sbox vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
      state
  else
    let state ←
      function.Key.start vrf_primitives.U64.Insts.Vrf_primitivesAsconLane { k1, k2, k3 }
        «public»
    vrf_primitives.ascon.State.sbox vrf_primitives.U64.Insts.Vrf_primitivesAsconLane state

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::AffineState}::of]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.AffineState.of
  (inverse : Bool) («public» : vrf_primitives.ascon.State Std.U64) :
  Result circuit.AffineState
  := do
  let constant ← circuit.layer inverse «public» 0#u64 0#u64 0#u64
  let i ← lift (~~~ 0#u64)
  let at_k1 ← circuit.layer inverse «public» i 0#u64 0#u64
  let i1 ← lift (~~~ 0#u64)
  let at_k2 ← circuit.layer inverse «public» 0#u64 i1 0#u64
  let i2 ← lift (~~~ 0#u64)
  let at_k3 ← circuit.layer inverse «public» 0#u64 0#u64 i2
  let i3 ← lift (~~~ 0#u64)
  let i4 ← lift (~~~ 0#u64)
  let at_both ← circuit.layer inverse «public» i3 i4 0#u64
  let s ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane constant
      at_k1
  let s1 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane constant
      at_k2
  let s2 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane constant
      at_k3
  let s3 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane constant
      at_k1
  let s4 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s3 at_k2
  let s5 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s4 at_both
  ok { constant, k1 := s, k2 := s1, k3 := s2, k1_and_k2 := s5 }

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::AffineState}::last]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.AffineState.last
  (value : Array Std.U64 5#usize) : Result circuit.AffineState := do
  let «public» ←
    vrf_primitives.ascon.State.inverse_linear vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
      value
  circuit.AffineState.of true «public»

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::AffineState}::first]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.AffineState.first
  (point : Array Std.U64 5#usize) : Result circuit.AffineState := do
  let «public» ←
    vrf_primitives.ascon.State.add_constant vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
      point 0#usize
  circuit.AffineState.of false «public»

/-- [ascon_ring_vrf::circuit::weights_of_bits]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.weights_of_bits_loop.body
  (packed : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Array primitives.field.Gf128 320#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 320#usize)) (Array primitives.field.Gf128
    320#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let i1 ← i / 128#usize
    let g ← Slice.index_usize packed i1
    let i2 ← i % 128#usize
    let i3 ← 1#u128 <<< i2
    let g1 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g i3
    let a ← Array.update weights i g1
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::circuit::weights_of_bits]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.weights_of_bits_loop
  (iter : core.ops.range.Range Std.Usize)
  (packed : Slice primitives.field.Gf128)
  (weights : Array primitives.field.Gf128 320#usize) :
  Result (Array primitives.field.Gf128 320#usize)
  := do
  loop
    (fun (iter1, weights1) => circuit.weights_of_bits_loop.body packed iter1
      weights1)
    (iter, weights)

/-- [ascon_ring_vrf::circuit::weights_of_bits]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.weights_of_bits
  (packed : Slice primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 320#usize)
  := do
  let weights := Array.repeat 320#usize primitives.field.Gf128.ZERO
  circuit.weights_of_bits_loop
    { start := 0#usize, «end» := circuit.STATE_BITS } packed weights

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::Constraints}::new]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.Constraints.new
  (statement : proof.Statement) (value : Array Std.U64 5#usize)
  (h2 : Array Std.U64 4#usize) :
  Result circuit.Constraints
  := do
  let weights ← oracle.constraint_weights statement.suite h2
  let i ← circuit.PACKED_KEY + ring.PACKED_KEY_LEN
  let packed_key ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      primitives.field.Gf128) weights
      { start := circuit.PACKED_KEY, «end» := i }
  let a ← oracle.input_point statement.input
  let «as» ← circuit.AffineState.first a
  let as1 ← circuit.AffineState.last value
  let a1 ← oracle.key_point
  let as2 ← circuit.AffineState.first a1
  let a2 ← circuit.weights_of_bits packed_key
  let v ← ring.Ring.table statement.ring packed_key
  ok
    {
      input_1 := «as»,
      input_11 := as1,
      key_1 := as2,
      weights,
      public_key_weights := a2,
      table := v
    }

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::and]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.and
  (self : circuit.WireLane) (other : circuit.WireLane) :
  Result circuit.WireLane
  := do
  let lane ← backend.mul_each self other
  ok lane

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::xor]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor_loop.body
  (iter : core.ops.range.Range Std.Usize) (other : circuit.WireLane)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.WireLane ×
    (Array primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128
    64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some i =>
    let (g, index_mut_back) ← Array.index_mut_usize lane i
    let g1 ← Array.index_usize other i
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g1
    let a := index_mut_back g2
    ok (cont (iter1, other, a))

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::xor]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor_loop
  (iter : core.ops.range.Range Std.Usize) (other : circuit.WireLane)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, other1, lane1) =>
      circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor_loop.body iter1 other1
      lane1)
    (iter, other, lane)

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::xor]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor
  (self : circuit.WireLane) (other : circuit.WireLane) :
  Result circuit.WireLane
  := do
  let lane ←
    circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor_loop
      { start := 0#usize, «end» := 64#usize } other self
  ok lane

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::add_rotations]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.add_rotations_loop.body
  (x : Array primitives.field.Gf128 64#usize) (a : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some i =>
    let g ← Array.index_usize x i
    let i1 ← i + a
    let i2 ← i1 % 64#usize
    let g1 ← Array.index_usize x i2
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1
    let i3 ← i + b
    let i4 ← i3 % 64#usize
    let g3 ← Array.index_usize x i4
    let g4 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g2 g3
    let a1 ← Array.update lane i g4
    ok (cont (iter1, a1))

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::add_rotations]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.add_rotations_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : Array primitives.field.Gf128 64#usize) (a : Std.Usize) (b : Std.Usize)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, lane1) =>
      circuit.WireLane.Insts.Vrf_primitivesAsconLane.add_rotations_loop.body x
      a b iter1 lane1)
    (iter, lane)

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::add_rotations]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.add_rotations
  (self : circuit.WireLane) (a : Std.U32) (b : Std.U32) :
  Result circuit.WireLane
  := do
  let a1 ← lift (UScalar.cast .Usize a)
  let b1 ← lift (UScalar.cast .Usize b)
  let lane ←
    circuit.WireLane.Insts.Vrf_primitivesAsconLane.add_rotations_loop
      { start := 0#usize, «end» := 64#usize } self a1 b1 self
  ok lane

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::not]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.not_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some i =>
    let (g, index_mut_back) ← Array.index_mut_usize lane i
    let g1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g
        primitives.field.Gf128.ONE
    let a := index_mut_back g1
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::not]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.not_loop
  (iter : core.ops.range.Range Std.Usize)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, lane1) =>
      circuit.WireLane.Insts.Vrf_primitivesAsconLane.not_loop.body iter1 lane1)
    (iter, lane)

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::not]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.not
  (self : circuit.WireLane) : Result circuit.WireLane := do
  let lane ←
    circuit.WireLane.Insts.Vrf_primitivesAsconLane.not_loop
      { start := 0#usize, «end» := 64#usize } self
  ok lane

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::from_bits]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits_loop.body
  (bits : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some i =>
    let i1 ← bits >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let g ← primitives.field.Gf128.from_bit i2
    let a ← Array.update lane i g
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::from_bits]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U64)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, lane1) =>
      circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits_loop.body bits
      iter1 lane1)
    (iter, lane)

/-- [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}::from_bits]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits
  (bits : Std.U64) : Result circuit.WireLane := do
  let lane := Array.repeat 64#usize primitives.field.Gf128.ZERO
  let lane1 ←
    circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits_loop
      { start := 0#usize, «end» := 64#usize } bits lane
  ok lane1

/-- [ascon_ring_vrf::circuit::{impl core::clone::Clone for ascon_ring_vrf::circuit::WireLane}::clone]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.CoreCloneClone.clone
  (self : circuit.WireLane) : Result circuit.WireLane := do
  ok self

/-- Trait implementation: [ascon_ring_vrf::circuit::{impl core::clone::Clone for ascon_ring_vrf::circuit::WireLane}]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.CoreCloneClone : core.clone.Clone circuit.WireLane
  := {
  clone := circuit.WireLane.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_ring_vrf::circuit::{impl core::marker::Copy for ascon_ring_vrf::circuit::WireLane}]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.CoreMarkerCopy : core.marker.Copy circuit.WireLane
  := {
  cloneInst := circuit.WireLane.Insts.CoreCloneClone
}

/-- Trait implementation: [ascon_ring_vrf::circuit::{impl vrf_primitives::ascon::Lane for ascon_ring_vrf::circuit::WireLane}]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.circuit.WireLane.Insts.Vrf_primitivesAsconLane : vrf_primitives.ascon.Lane
  circuit.WireLane := {
  coremarkerCopyInst := circuit.WireLane.Insts.CoreMarkerCopy
  from_bits := circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits
  xor := circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor
  and := circuit.WireLane.Insts.Vrf_primitivesAsconLane.and
  not := circuit.WireLane.Insts.Vrf_primitivesAsconLane.not
  add_rotations := circuit.WireLane.Insts.Vrf_primitivesAsconLane.add_rotations
}

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::WireLane}::read]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.WireLane.read_loop.body
  (point : Slice primitives.field.Gf128) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some i =>
    let i1 ← start + i
    let g ← Slice.index_usize point i1
    let a ← Array.update lane i g
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::WireLane}::read]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.WireLane.read_loop
  (iter : core.ops.range.Range Std.Usize)
  (point : Slice primitives.field.Gf128) (start : Std.Usize)
  (lane : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, lane1) => circuit.WireLane.read_loop.body point start iter1
      lane1)
    (iter, lane)

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::WireLane}::read]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.WireLane.read
  (point : Slice primitives.field.Gf128) (start : Std.Usize) (len : Std.Usize)
  :
  Result circuit.WireLane
  := do
  let lane := Array.repeat 64#usize primitives.field.Gf128.ZERO
  let lane1 ←
    circuit.WireLane.read_loop { start := 0#usize, «end» := len } point start
      lane
  ok lane1

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::WireLane}::select]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.WireLane.select
  (self : circuit.WireLane) (bits : Std.U64) : Result circuit.WireLane := do
  let wl ← circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits bits
  circuit.WireLane.Insts.Vrf_primitivesAsconLane.and wl self

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::AffineState}::evaluate]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.AffineState.evaluate_loop.body
  (key : function.Key circuit.WireLane) (k1_and_k2 : circuit.WireLane)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.AffineState)
  (a : Array circuit.WireLane 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.AffineState ×
    (Array circuit.WireLane 5#usize)) (Array circuit.WireLane 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let a1 := self.constant
    let i1 ← Array.index_usize a1 i
    let wl ← circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits i1
    let a2 := self.k1
    let i2 ← Array.index_usize a2 i
    let wl1 ← circuit.WireLane.select key.k1 i2
    let wl2 ← circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor wl wl1
    let a3 := self.k2
    let i3 ← Array.index_usize a3 i
    let wl3 ← circuit.WireLane.select key.k2 i3
    let wl4 ← circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor wl2 wl3
    let a4 := self.k3
    let i4 ← Array.index_usize a4 i
    let wl5 ← circuit.WireLane.select key.k3 i4
    let wl6 ← circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor wl4 wl5
    let a5 := self.k1_and_k2
    let i5 ← Array.index_usize a5 i
    let wl7 ← circuit.WireLane.select k1_and_k2 i5
    let wl8 ← circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor wl6 wl7
    let a6 ← Array.update a i wl8
    ok (cont (iter1,
      {
        constant := self.constant,
        k1 := self.k1,
        k2 := self.k2,
        k3 := self.k3,
        k1_and_k2 := self.k1_and_k2
      }, a6))

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::AffineState}::evaluate]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.AffineState.evaluate_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.AffineState)
  (key : function.Key circuit.WireLane) (k1_and_k2 : circuit.WireLane)
  (a : Array circuit.WireLane 5#usize) :
  Result (Array circuit.WireLane 5#usize)
  := do
  loop
    (fun (iter1, self1, a1) => circuit.AffineState.evaluate_loop.body key
      k1_and_k2 iter1 self1 a1)
    (iter, self, a)

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::AffineState}::evaluate]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.AffineState.evaluate
  (self : circuit.AffineState) (key : function.Key circuit.WireLane)
  (k1_and_k2 : circuit.WireLane) :
  Result (vrf_primitives.ascon.State circuit.WireLane)
  := do
  let wl ← circuit.WireLane.Insts.Vrf_primitivesAsconLane.from_bits 0#u64
  let a := Array.repeat 5#usize wl
  let a1 ←
    circuit.AffineState.evaluate_loop { start := 0#usize, «end» := 5#usize }
      self key k1_and_k2 a
  ok a1

/-- [ascon_ring_vrf::circuit::weigh]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.weigh_loop.body
  (weights : Slice primitives.field.Gf128) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (state : vrf_primitives.ascon.State circuit.WireLane)
  (sum : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (vrf_primitives.ascon.State circuit.WireLane) × primitives.field.Gf128)
    primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← start + i1
    let i3 ← 64#usize * i
    let i4 ← start + i3
    let i5 ← i4 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.field.Gf128) weights { start := i2, «end» := i5 }
    let wl ← Array.index_usize state i
    let s1 ← lift (Array.to_slice wl)
    let g ← backend.dot s s1
    let sum1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g
    ok (cont (iter1, state, sum1))

/-- [ascon_ring_vrf::circuit::weigh]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.weigh_loop
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice primitives.field.Gf128) (start : Std.Usize)
  (state : vrf_primitives.ascon.State circuit.WireLane)
  (sum : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, state1, sum1) => circuit.weigh_loop.body weights start iter1
      state1 sum1)
    (iter, state, sum)

/-- [ascon_ring_vrf::circuit::weigh]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.circuit.weigh
  (weights : Slice primitives.field.Gf128) (start : Std.Usize)
  (state : vrf_primitives.ascon.State circuit.WireLane) :
  Result primitives.field.Gf128
  := do
  circuit.weigh_loop { start := 0#usize, «end» := 5#usize } weights start state
    primitives.field.Gf128.ZERO

/-- [ascon_ring_vrf::circuit::gap]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.gap
  (first : vrf_primitives.ascon.State circuit.WireLane) (start : Std.Usize)
  (last : vrf_primitives.ascon.State circuit.WireLane) :
  Result (vrf_primitives.ascon.State circuit.WireLane)
  := do
  let i ← start + 3#usize
  let forwards ←
    vrf_primitives.ascon.State.forwards
      circuit.WireLane.Insts.Vrf_primitivesAsconLane first start i
  let i1 ← start + 3#usize
  let i2 ← start + 5#usize
  let s ←
    vrf_primitives.ascon.State.backwards
      circuit.WireLane.Insts.Vrf_primitivesAsconLane last i1 i2
  vrf_primitives.ascon.State.xor circuit.WireLane.Insts.Vrf_primitivesAsconLane
    forwards s

/-- [ascon_ring_vrf::circuit::read_state]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.read_state
  (point : Slice primitives.field.Gf128) (start : Std.Usize) :
  Result (vrf_primitives.ascon.State circuit.WireLane)
  := do
  let wl ← circuit.WireLane.read point start 64#usize
  let i ← start + 64#usize
  let wl1 ← circuit.WireLane.read point i 64#usize
  let i1 ← start + 128#usize
  let wl2 ← circuit.WireLane.read point i1 64#usize
  let i2 ← start + 192#usize
  let wl3 ← circuit.WireLane.read point i2 64#usize
  let i3 ← start + 256#usize
  let wl4 ← circuit.WireLane.read point i3 64#usize
  ok (Array.make 5#usize [ wl, wl1, wl2, wl3, wl4 ])

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::Constraints}::evaluate]: loop body 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.circuit.Constraints.evaluate_loop.body
  (point : Slice primitives.field.Gf128)
  (weights : alloc.vec.Vec primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize) (sum : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← circuit.BOOLEAN + i
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        primitives.field.Gf128) weights i1
    let g1 ← Slice.index_usize point i
    let g2 ← Slice.index_usize point i
    let g3 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g1 g2
    let g4 ← Slice.index_usize point i
    let g5 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g3 g4
    let g6 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g g5
    let sum1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g6
    ok (cont (iter1, sum1))

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::Constraints}::evaluate]: loop 0:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.circuit.Constraints.evaluate_loop
  (iter : core.ops.range.Range Std.Usize)
  (point : Slice primitives.field.Gf128)
  (weights : alloc.vec.Vec primitives.field.Gf128)
  (sum : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, sum1) => circuit.Constraints.evaluate_loop.body point weights
      iter1 sum1)
    (iter, sum)

/-- [ascon_ring_vrf::circuit::{ascon_ring_vrf::circuit::Constraints}::evaluate]:
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
def _root_.ascon_ring_vrf.circuit.Constraints.evaluate
  (self : circuit.Constraints) (point : Slice primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let wl ← circuit.WireLane.read point 0#usize 64#usize
  let wl1 ← circuit.WireLane.read point circuit.K2 64#usize
  let wl2 ← circuit.WireLane.read point circuit.K3 32#usize
  let k1_and_k2 ← circuit.WireLane.read point circuit.K1_AND_K2 64#usize
  let input_6 ← circuit.read_state point circuit.INPUT_6
  let key_6 ← circuit.read_state point circuit.KEY_6
  let key_11 ← circuit.read_state point circuit.KEY_11
  let i ← circuit.SELECTOR + params.SELECTOR_BITS
  let selector ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      primitives.field.Gf128) point { start := circuit.SELECTOR, «end» := i }
  let wl3 ← circuit.WireLane.Insts.Vrf_primitivesAsconLane.and wl wl1
  let product ←
    circuit.WireLane.Insts.Vrf_primitivesAsconLane.xor k1_and_k2 wl3
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      primitives.field.Gf128) self.weights { «end» := circuit.GAPS }
  let s1 ← lift (Array.to_slice product)
  let sum ← backend.dot s s1
  let input_1 ←
    circuit.AffineState.evaluate self.input_1
      { k1 := wl, k2 := wl1, k3 := wl2 } k1_and_k2
  let input_11 ←
    vrf_primitives.ascon.State.linear
      circuit.WireLane.Insts.Vrf_primitivesAsconLane input_1
  let input_111 ←
    circuit.AffineState.evaluate self.input_11
      { k1 := wl, k2 := wl1, k3 := wl2 } k1_and_k2
  let input_112 ←
    vrf_primitives.ascon.State.add_constant
      circuit.WireLane.Insts.Vrf_primitivesAsconLane input_111 11#usize
  let key_1 ←
    circuit.AffineState.evaluate self.key_1 { k1 := wl, k2 := wl1, k3 := wl2 }
      k1_and_k2
  let key_12 ←
    vrf_primitives.ascon.State.linear
      circuit.WireLane.Insts.Vrf_primitivesAsconLane key_1
  let s2 := alloc.vec.Vec.deref self.weights
  let s3 ← circuit.gap input_11 1#usize input_6
  let g ← circuit.weigh s2 circuit.GAPS s3
  let sum1 ←
    primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g
  let s4 := alloc.vec.Vec.deref self.weights
  let i1 ← circuit.GAPS + circuit.STATE_BITS
  let s5 ← circuit.gap input_6 6#usize input_112
  let g1 ← circuit.weigh s4 i1 s5
  let sum2 ←
    primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum1 g1
  let s6 := alloc.vec.Vec.deref self.weights
  let i2 ← 2#usize * circuit.STATE_BITS
  let i3 ← circuit.GAPS + i2
  let s7 ← circuit.gap key_12 1#usize key_6
  let g2 ← circuit.weigh s6 i3 s7
  let sum3 ←
    primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum2 g2
  let s8 := alloc.vec.Vec.deref self.weights
  let i4 ← 3#usize * circuit.STATE_BITS
  let i5 ← circuit.GAPS + i4
  let s9 ← circuit.gap key_6 6#usize key_11
  let g3 ← circuit.weigh s8 i5 s9
  let sum4 ←
    primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum3 g3
  let i6 ← circuit.ONE_HOT + ring.ONE_HOT_CONSTRAINTS
  let one_hot ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      primitives.field.Gf128) self.weights
      { start := circuit.ONE_HOT, «end» := i6 }
  let a ← ring.one_hot selector
  let s10 ← lift (Array.to_slice a)
  let g4 ← backend.dot one_hot s10
  let sum5 ←
    primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum4 g4
  let s11 ← lift (Array.to_slice self.public_key_weights)
  let s12 ←
    function.Key.finish circuit.WireLane.Insts.Vrf_primitivesAsconLane
      { k1 := wl, k2 := wl1, k3 := wl2 } key_11 11#usize
  let g5 ← circuit.weigh s11 0#usize s12
  let sum6 ←
    primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum5 g5
  let s13 := alloc.vec.Vec.deref self.table
  let g6 ← ring.look_up selector s13
  let sum7 ←
    primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum6 g6
  let i7 ← params.WITNESS_BITS
  circuit.Constraints.evaluate_loop { start := 0#usize, «end» := i7 } point
    self.weights sum7

end ascon_ring_vrf
