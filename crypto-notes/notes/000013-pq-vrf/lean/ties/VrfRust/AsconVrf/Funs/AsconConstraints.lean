-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconCommitment
import VrfRust.AsconVrf.Funs.AsconFunction
import VrfRust.AsconVrf.Funs.AsconState
import VrfRust.AsconVrf.Funs.AsconStatement
import VrfRust.AsconVrf.Funs.AsconWires
import VrfRust.AsconVrf.Funs.PrimitivesField
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::ascon::constraints::DEGREE]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.constraints.DEGREE : Std.Usize := 9#usize

/-- [ascon_vrf::ascon::constraints::PRODUCT_CONSTRAINTS]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.constraints.PRODUCT_CONSTRAINTS : Result Std.Usize :=
  ascon.statement.WitnessBits.LEN + 64#usize

/-- [ascon_vrf::ascon::constraints::product_constraint]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.product_constraint
  (n : Std.Usize) : Result (Std.Usize × Std.Usize × Std.Usize) := do
  if n < ascon.statement.WitnessBits.LEN
  then ok (n, n, n)
  else
    let j ← n - ascon.statement.WitnessBits.LEN
    let i ← 64#usize + j
    let i1 ← 128#usize + j
    ok (j, i, i1)

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::RoundConstraints}::COUNT]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.constraints.RoundConstraints.COUNT : Result Std.Usize :=
  4#usize * ascon.state.STATE_BITS

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::Layer}::apply]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.Layer.apply
  (self : ascon.constraints.Layer)
  («public» : vrf_primitives.ascon.State Std.U64) (k1 : Std.U64) (k2 : Std.U64)
  (k3 : Std.U8) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  match self with
  | ascon.constraints.Layer.First =>
    let s ← ascon.function.Key.input_mask { k1, k2, k3 }
    let state ←
      vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane «public»
        s
    let state1 ←
      vrf_primitives.ascon.State.add_constant vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
        state 0#usize
    vrf_primitives.ascon.State.sbox vrf_primitives.U64.Insts.Vrf_primitivesAsconLane state1
  | ascon.constraints.Layer.Last =>
    let s ← ascon.function.Key.output_mask { k1, k2, k3 }
    let state ←
      vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane «public»
        s
    let state1 ←
      vrf_primitives.ascon.State.inverse_sbox vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
        state
    vrf_primitives.ascon.State.add_constant vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
      state1 11#usize

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::KeyedLayer}::new]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.KeyedLayer.new
  (layer : ascon.constraints.Layer)
  («public» : vrf_primitives.ascon.State Std.U64) :
  Result ascon.constraints.KeyedLayer
  := do
  let constant ← ascon.constraints.Layer.apply layer «public» 0#u64 0#u64 0#u8
  let s ←
    ascon.constraints.Layer.apply layer «public» core.num.U64.MAX 0#u64 0#u8
  let k1 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s constant
  let s1 ←
    ascon.constraints.Layer.apply layer «public» 0#u64 core.num.U64.MAX 0#u8
  let k2 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s1
      constant
  let s2 ←
    ascon.constraints.Layer.apply layer «public» 0#u64 0#u64 core.num.U8.MAX
  let k3 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s2
      constant
  let s3 ←
    ascon.constraints.Layer.apply layer «public» core.num.U64.MAX
      core.num.U64.MAX 0#u8
  let both ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s3
      constant
  let s4 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane both k1
  let s5 ←
    vrf_primitives.ascon.State.xor vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s4 k2
  ok { constant, coefficients := (Array.make 4#usize [ k1, k2, s5, k3 ]) }

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::RoundConstraints}::new]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.RoundConstraints.new
  (statement : ascon.statement.Statement) :
  Result ascon.constraints.RoundConstraints
  := do
  let s ← lift (Array.to_slice statement.value)
  let value ← ascon.state.load_state s 0#usize
  let value1 ←
    vrf_primitives.ascon.State.inverse_linear vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
      value
  let s1 ← ascon.statement.input_point statement.commitment statement.input
  let kl ← ascon.constraints.KeyedLayer.new ascon.constraints.Layer.First s1
  let kl1 ←
    ascon.constraints.KeyedLayer.new ascon.constraints.Layer.Last value1
  let s2 ← ascon.commitment.KeyCommitment.point statement.commitment
  let kl2 ← ascon.constraints.KeyedLayer.new ascon.constraints.Layer.First s2
  let s3 ← ascon.commitment.KeyCommitment.masked_state statement.commitment
  let v ← ascon.commitment.KeyCommitment.matrix statement.commitment
  ok
    {
      value_start := kl,
      value_end := kl1,
      commitment_start := kl2,
      commitment_end := { masked := s3, matrix := v }
    }

/-- [ascon_vrf::ascon::constraints::NIBBLES]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.constraints.NIBBLES : Result Std.Usize :=
  2#usize * ascon.function.LIFTED_KEY_BYTES

/-- [ascon_vrf::ascon::constraints::row_sum]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.row_sum_loop.body
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize)
  (row : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some n =>
    let i ← n / 16#usize
    let i1 ← Array.index_usize row i
    let i2 ← n % 16#usize
    let i3 ← 4#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← i4 % 16#u64
    let i6 ← lift (UScalar.cast .Usize i5)
    let a ← Array.index_usize tables n
    let g ← Array.index_usize a i6
    let sum1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g
    ok (cont (iter1, sum1))

/-- [ascon_vrf::ascon::constraints::row_sum]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.row_sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize)
  (row : Array Std.U64 4#usize) (sum : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, sum1) => ascon.constraints.row_sum_loop.body tables row iter1
      sum1)
    (iter, sum)

/-- [ascon_vrf::ascon::constraints::row_sum]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.row_sum
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize)
  (row : Array Std.U64 4#usize) :
  Result primitives.field.Gf128
  := do
  let sum ← primitives.field.Gf128.ZERO
  let i ← ascon.constraints.NIBBLES
  ascon.constraints.row_sum_loop { start := 0#usize, «end» := i } tables row
    sum

/-- [ascon_vrf::ascon::constraints::subset_sums]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.subset_sums_loop0_loop0.body
  («at» : Std.Usize) (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : ascon.wires.Wires) (table : Array primitives.field.Gf128 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ascon.wires.Wires ×
    (Array primitives.field.Gf128 16#usize)) (ascon.wires.Wires × (Array
    primitives.field.Gf128 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wires, table))
  | some subset =>
    let g ← Array.index_usize table subset
    let i ← «at» + t
    let g1 ← Array.index_usize wires i
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1
    let i1 ← 1#usize <<< t
    let i2 ← i1 + subset
    let a ← Array.update table i2 g2
    ok (cont (iter1, wires, a))

/-- [ascon_vrf::ascon::constraints::subset_sums]: loop 1:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.subset_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (wires : ascon.wires.Wires)
  («at» : Std.Usize) (table : Array primitives.field.Gf128 16#usize)
  (t : Std.Usize) :
  Result (ascon.wires.Wires × (Array primitives.field.Gf128 16#usize))
  := do
  loop
    (fun (iter1, wires1, table1) =>
      ascon.constraints.subset_sums_loop0_loop0.body «at» t iter1 wires1
      table1)
    (iter, wires, table)

/-- [ascon_vrf::ascon::constraints::subset_sums]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.subset_sums_loop0.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : ascon.wires.Wires) (table : Array primitives.field.Gf128 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ascon.wires.Wires ×
    (Array primitives.field.Gf128 16#usize)) (Array primitives.field.Gf128
    16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some t =>
    let i ← 1#usize <<< t
    let (wires1, table1) ←
      ascon.constraints.subset_sums_loop0_loop0
        { start := 0#usize, «end» := i } wires «at» table t
    ok (cont (iter1, wires1, table1))

/-- [ascon_vrf::ascon::constraints::subset_sums]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.subset_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (wires : ascon.wires.Wires)
  («at» : Std.Usize) (table : Array primitives.field.Gf128 16#usize) :
  Result (Array primitives.field.Gf128 16#usize)
  := do
  loop
    (fun (iter1, wires1, table1) => ascon.constraints.subset_sums_loop0.body
      «at» iter1 wires1 table1)
    (iter, wires, table)

/-- [ascon_vrf::ascon::constraints::subset_sums]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.subset_sums
  (wires : ascon.wires.Wires) («at» : Std.Usize) :
  Result (Array primitives.field.Gf128 16#usize)
  := do
  let g ← primitives.field.Gf128.ZERO
  let table := Array.repeat 16#usize g
  ascon.constraints.subset_sums_loop0 { start := 0#usize, «end» := 4#usize }
    wires «at» table

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::MaskedState}::at]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.MaskedState.at_loop0.body
  (key : Array ascon.wires.Wires 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    primitives.field.Gf128 16#usize) 50#usize)) (Array (Array
    primitives.field.Gf128 16#usize) 50#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tables)
  | some n =>
    let i ← n / 16#usize
    let w ← Array.index_usize key i
    let i1 ← n % 16#usize
    let i2 ← 4#usize * i1
    let a ← ascon.constraints.subset_sums w i2
    let a1 ← Array.update tables n a
    ok (cont (iter1, a1))

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::MaskedState}::at]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.MaskedState.at_loop0
  (iter : core.ops.range.Range Std.Usize)
  (key : Array ascon.wires.Wires 4#usize)
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize) :
  Result (Array (Array primitives.field.Gf128 16#usize) 50#usize)
  := do
  loop
    (fun (iter1, tables1) => ascon.constraints.MaskedState.at_loop0.body key
      iter1 tables1)
    (iter, tables)

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::MaskedState}::at]: loop body 2:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.MaskedState.at_loop1_loop0.body
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lanes : Array ascon.wires.Wires 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ascon.wires.Wires 5#usize)) (Array ascon.wires.Wires 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some j =>
    let (w, index_mut_back) ← Array.index_mut_usize lanes i
    let (g, index_mut_back1) ← Array.index_mut_usize w j
    let i1 ← 64#usize * i
    let i2 ← i1 + j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        4#usize)) v i2
    let g1 ← ascon.constraints.row_sum tables a
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g1
    let a1 := index_mut_back1 g2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::MaskedState}::at]: loop 2:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.MaskedState.at_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize)
  (lanes : Array ascon.wires.Wires 5#usize) (i : Std.Usize) :
  Result (Array ascon.wires.Wires 5#usize)
  := do
  loop
    (fun (iter1, lanes1) => ascon.constraints.MaskedState.at_loop1_loop0.body v
      tables i iter1 lanes1)
    (iter, lanes)

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::MaskedState}::at]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.MaskedState.at_loop1.body
  (self : ascon.constraints.MaskedState)
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Array ascon.wires.Wires 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ascon.wires.Wires 5#usize)) (Array ascon.wires.Wires 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some i =>
    let a := self.masked
    let i1 ← Array.index_usize a i
    let w ← ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.from_bits i1
    let a1 ← Array.update lanes i w
    let lanes1 ←
      ascon.constraints.MaskedState.at_loop1_loop0
        { start := 0#usize, «end» := 64#usize } self.matrix tables a1 i
    ok (cont (iter1, lanes1))

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::MaskedState}::at]: loop 1:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.MaskedState.at_loop1
  (iter : core.ops.range.Range Std.Usize)
  (self : ascon.constraints.MaskedState)
  (tables : Array (Array primitives.field.Gf128 16#usize) 50#usize)
  (lanes : Array ascon.wires.Wires 5#usize) :
  Result (Array ascon.wires.Wires 5#usize)
  := do
  loop
    (fun (iter1, lanes1) => ascon.constraints.MaskedState.at_loop1.body self
      tables iter1 lanes1)
    (iter, lanes)

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::MaskedState}::at]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.MaskedState.at
  (self : ascon.constraints.MaskedState)
  (key : Array ascon.wires.Wires 4#usize) :
  Result (vrf_primitives.ascon.State ascon.wires.Wires)
  := do
  let g ← primitives.field.Gf128.ZERO
  let a := Array.repeat 16#usize g
  let tables := Array.repeat 50#usize a
  let i ← ascon.constraints.NIBBLES
  let tables1 ←
    ascon.constraints.MaskedState.at_loop0 { start := 0#usize, «end» := i } key
      tables
  let g1 ← primitives.field.Gf128.ZERO
  let a1 := Array.repeat 64#usize g1
  let lanes := Array.repeat 5#usize a1
  let lanes1 ←
    ascon.constraints.MaskedState.at_loop1
      { start := 0#usize, «end» := 5#usize } self tables1 lanes
  ok lanes1

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::KeyedLayer}::at]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.KeyedLayer.at_loop0_loop0.body
  (a : Array (vrf_primitives.ascon.State Std.U64) 4#usize)
  (key : Array ascon.wires.Wires 4#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Array ascon.wires.Wires 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ascon.wires.Wires 5#usize)) (Array ascon.wires.Wires 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some n =>
    let (w, index_mut_back) ← Array.index_mut_usize lanes i
    let w1 ← Array.index_usize key n
    let s ← Array.index_usize a n
    let i1 ← Array.index_usize s i
    let w2 ← ascon.wires.Wires.add_selected w w1 i1
    let a1 := index_mut_back w2
    ok (cont (iter1, a1))

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::KeyedLayer}::at]: loop 1:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.KeyedLayer.at_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (vrf_primitives.ascon.State Std.U64) 4#usize)
  (key : Array ascon.wires.Wires 4#usize)
  (lanes : Array ascon.wires.Wires 5#usize) (i : Std.Usize) :
  Result (Array ascon.wires.Wires 5#usize)
  := do
  loop
    (fun (iter1, lanes1) => ascon.constraints.KeyedLayer.at_loop0_loop0.body a
      key i iter1 lanes1)
    (iter, lanes)

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::KeyedLayer}::at]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.KeyedLayer.at_loop0.body
  (self : ascon.constraints.KeyedLayer) (key : Array ascon.wires.Wires 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Array ascon.wires.Wires 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ascon.wires.Wires 5#usize)) (Array ascon.wires.Wires 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some i =>
    let a := self.constant
    let i1 ← Array.index_usize a i
    let w ← ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.from_bits i1
    let a1 ← Array.update lanes i w
    let lanes1 ←
      ascon.constraints.KeyedLayer.at_loop0_loop0
        { start := 0#usize, «end» := 4#usize } self.coefficients key a1 i
    ok (cont (iter1, lanes1))

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::KeyedLayer}::at]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.KeyedLayer.at_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ascon.constraints.KeyedLayer)
  (key : Array ascon.wires.Wires 4#usize)
  (lanes : Array ascon.wires.Wires 5#usize) :
  Result (Array ascon.wires.Wires 5#usize)
  := do
  loop
    (fun (iter1, lanes1) => ascon.constraints.KeyedLayer.at_loop0.body self key
      iter1 lanes1)
    (iter, lanes)

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::KeyedLayer}::at]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.KeyedLayer.at
  (self : ascon.constraints.KeyedLayer) (key : Array ascon.wires.Wires 4#usize)
  :
  Result (vrf_primitives.ascon.State ascon.wires.Wires)
  := do
  let g ← primitives.field.Gf128.ZERO
  let a := Array.repeat 64#usize g
  let lanes := Array.repeat 5#usize a
  let lanes1 ←
    ascon.constraints.KeyedLayer.at_loop0
      { start := 0#usize, «end» := 5#usize } self key lanes
  ok lanes1

/-- [ascon_vrf::ascon::constraints::weigh]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.weigh_loop.body
  (weights : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (state : vrf_primitives.ascon.State ascon.wires.Wires)
  (sum : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (vrf_primitives.ascon.State ascon.wires.Wires) × primitives.field.Gf128)
    primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let w ← Array.index_usize state i
    let s ← lift (Array.to_slice w)
    let i1 ← 64#usize * i
    let i2 ← 64#usize * i
    let i3 ← i2 + 64#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.field.Gf128) weights { start := i1, «end» := i3 }
    let g ← primitives.field.Gf128.dot s s1
    let sum1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g
    ok (cont (iter1, state, sum1))

/-- [ascon_vrf::ascon::constraints::weigh]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.weigh_loop
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice primitives.field.Gf128)
  (state : vrf_primitives.ascon.State ascon.wires.Wires)
  (sum : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, state1, sum1) => ascon.constraints.weigh_loop.body weights
      iter1 state1 sum1)
    (iter, state, sum)

/-- [ascon_vrf::ascon::constraints::weigh]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.weigh
  (weights : Slice primitives.field.Gf128)
  (state : vrf_primitives.ascon.State ascon.wires.Wires) :
  Result primitives.field.Gf128
  := do
  let sum ← primitives.field.Gf128.ZERO
  ascon.constraints.weigh_loop { start := 0#usize, «end» := 5#usize } weights
    state sum

/-- [ascon_vrf::ascon::constraints::weigh_call]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.weigh_call
  (weights : Slice primitives.field.Gf128)
  (start : vrf_primitives.ascon.State ascon.wires.Wires)
  (middle : vrf_primitives.ascon.State ascon.wires.Wires)
  («end» : vrf_primitives.ascon.State ascon.wires.Wires) :
  Result primitives.field.Gf128
  := do
  let start1 ←
    vrf_primitives.ascon.State.linear
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane start
  let s ←
    vrf_primitives.ascon.State.forwards
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane start1 1#usize 4#usize
  let s1 ←
    vrf_primitives.ascon.State.backwards
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane middle 4#usize 6#usize
  let after_round_4 ←
    vrf_primitives.ascon.State.xor
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane s s1
  let s2 ←
    vrf_primitives.ascon.State.forwards
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane middle 6#usize 9#usize
  let s3 ←
    vrf_primitives.ascon.State.backwards
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane «end» 9#usize 11#usize
  let after_round_9 ←
    vrf_primitives.ascon.State.xor
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane s2 s3
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      primitives.field.Gf128) weights { «end» := ascon.state.STATE_BITS }
  let g ← ascon.constraints.weigh s4 after_round_4
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice primitives.field.Gf128)
      weights { start := ascon.state.STATE_BITS }
  let g1 ← ascon.constraints.weigh s5 after_round_9
  primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1

/-- [ascon_vrf::ascon::constraints::load_wires]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.constraints.load_wires_loop.body
  (point : Slice primitives.field.Gf128) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lanes : Array ascon.wires.Wires 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    ascon.wires.Wires 5#usize)) (Array ascon.wires.Wires 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← «at» + i1
    let w ← ascon.wires.Wires.load point i2 64#usize
    let a ← Array.update lanes i w
    ok (cont (iter1, a))

/-- [ascon_vrf::ascon::constraints::load_wires]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.constraints.load_wires_loop
  (iter : core.ops.range.Range Std.Usize)
  (point : Slice primitives.field.Gf128) («at» : Std.Usize)
  (lanes : Array ascon.wires.Wires 5#usize) :
  Result (Array ascon.wires.Wires 5#usize)
  := do
  loop
    (fun (iter1, lanes1) => ascon.constraints.load_wires_loop.body point «at»
      iter1 lanes1)
    (iter, lanes)

/-- [ascon_vrf::ascon::constraints::load_wires]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.load_wires
  (point : Slice primitives.field.Gf128) («at» : Std.Usize) :
  Result (vrf_primitives.ascon.State ascon.wires.Wires)
  := do
  let g ← primitives.field.Gf128.ZERO
  let a := Array.repeat 64#usize g
  let lanes := Array.repeat 5#usize a
  let lanes1 ←
    ascon.constraints.load_wires_loop { start := 0#usize, «end» := 5#usize }
      point «at» lanes
  ok lanes1

/-- [ascon_vrf::ascon::constraints::{ascon_vrf::ascon::constraints::RoundConstraints}::evaluate]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.RoundConstraints.evaluate
  (self : ascon.constraints.RoundConstraints)
  (weights : Slice primitives.field.Gf128)
  (point : Slice primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let w ← ascon.wires.Wires.load point 0#usize 64#usize
  let w1 ← ascon.wires.Wires.load point 64#usize 64#usize
  let w2 ← ascon.wires.Wires.load point 128#usize 64#usize
  let i ← 2#usize * ascon.state.STATE_BITS
  let i1 ← 192#usize + i
  let w3 ← ascon.wires.Wires.load point i1 8#usize
  let i2 ← ascon.constraints.RoundConstraints.COUNT
  let i3 ← i2 / 2#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      primitives.field.Gf128) weights { «end» := i3 }
  let s1 ←
    ascon.constraints.KeyedLayer.at self.value_start
      (Array.make 4#usize [ w, w1, w2, w3 ])
  let s2 ← ascon.constraints.load_wires point 192#usize
  let s3 ←
    ascon.constraints.KeyedLayer.at self.value_end
      (Array.make 4#usize [ w, w1, w2, w3 ])
  let value_call ← ascon.constraints.weigh_call s s1 s2 s3
  let i4 ← ascon.constraints.RoundConstraints.COUNT
  let i5 ← i4 / 2#usize
  let s4 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice primitives.field.Gf128)
      weights { start := i5 }
  let s5 ←
    ascon.constraints.KeyedLayer.at self.commitment_start
      (Array.make 4#usize [ w, w1, w2, w3 ])
  let i6 ← 192#usize + ascon.state.STATE_BITS
  let s6 ← ascon.constraints.load_wires point i6
  let s7 ←
    ascon.constraints.MaskedState.at self.commitment_end
      (Array.make 4#usize [ w, w1, w2, w3 ])
  let commitment_call ← ascon.constraints.weigh_call s4 s5 s6 s7
  primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add value_call
    commitment_call

/-- [ascon_vrf::ascon::constraints::{impl core::clone::Clone for ascon_vrf::ascon::constraints::Layer}::clone]:
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
def _root_.ascon_vrf.ascon.constraints.Layer.Insts.CoreCloneClone.clone
  (self : ascon.constraints.Layer) : Result ascon.constraints.Layer := do
  ok self

/-- Trait implementation: [ascon_vrf::ascon::constraints::{impl core::clone::Clone for ascon_vrf::ascon::constraints::Layer}]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.constraints.Layer.Insts.CoreCloneClone : core.clone.Clone
  ascon.constraints.Layer := {
  clone := ascon.constraints.Layer.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::ascon::constraints::{impl core::marker::Copy for ascon_vrf::ascon::constraints::Layer}]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.constraints.Layer.Insts.CoreMarkerCopy : core.marker.Copy
  ascon.constraints.Layer := {
  cloneInst := ascon.constraints.Layer.Insts.CoreCloneClone
}

end ascon_vrf
