-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconFunction
import VrfRust.AsconVrf.Funs.AsconState
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::ascon::commitment::HALF_BYTES]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.commitment.HALF_BYTES : Result Std.Usize := do
  let i ← ascon.state.STATE_BYTES
  i / 2#usize

/-- [ascon_vrf::ascon::commitment::HALF_ROWS]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.commitment.HALF_ROWS : Result Std.Usize := do
  let i ← ascon.commitment.HALF_BYTES
  8#usize * i

/-- [ascon_vrf::ascon::commitment::{impl core::clone::Clone for ascon_vrf::ascon::commitment::KeyCommitment}::clone]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.Insts.CoreCloneClone.clone
  (self : ascon.commitment.KeyCommitment) :
  Result ascon.commitment.KeyCommitment
  := do
  ok self

/-- Trait implementation: [ascon_vrf::ascon::commitment::{impl core::clone::Clone for ascon_vrf::ascon::commitment::KeyCommitment}]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.Insts.CoreCloneClone : core.clone.Clone
  ascon.commitment.KeyCommitment := {
  clone := ascon.commitment.KeyCommitment.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::ascon::commitment::{impl core::marker::Copy for ascon_vrf::ascon::commitment::KeyCommitment}]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.Insts.CoreMarkerCopy : core.marker.Copy
  ascon.commitment.KeyCommitment := {
  cloneInst := ascon.commitment.KeyCommitment.Insts.CoreCloneClone
}

/-- Trait implementation: [ascon_vrf::ascon::commitment::{impl core::marker::StructuralPartialEq for ascon_vrf::ascon::commitment::KeyCommitment}]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq ascon.commitment.KeyCommitment := {
}

/-- [ascon_vrf::ascon::commitment::{impl core::cmp::PartialEq<ascon_vrf::ascon::commitment::KeyCommitment> for ascon_vrf::ascon::commitment::KeyCommitment}::eq]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.Insts.CoreCmpPartialEqKeyCommitment.eq
  (self : ascon.commitment.KeyCommitment)
  (other : ascon.commitment.KeyCommitment) :
  Result Bool
  := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self other

/-- Trait implementation: [ascon_vrf::ascon::commitment::{impl core::cmp::PartialEq<ascon_vrf::ascon::commitment::KeyCommitment> for ascon_vrf::ascon::commitment::KeyCommitment}]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.Insts.CoreCmpPartialEqKeyCommitment :
  core.cmp.PartialEq ascon.commitment.KeyCommitment
  ascon.commitment.KeyCommitment := {
  eq := ascon.commitment.KeyCommitment.Insts.CoreCmpPartialEqKeyCommitment.eq
}

/-- [ascon_vrf::ascon::commitment::{impl core::cmp::Eq for ascon_vrf::ascon::commitment::KeyCommitment}::assert_fields_are_eq]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.Insts.CoreCmpEq.assert_fields_are_eq
  (self : ascon.commitment.KeyCommitment) : Result Unit := do
  ok ()

/-- Trait implementation: [ascon_vrf::ascon::commitment::{impl core::cmp::Eq for ascon_vrf::ascon::commitment::KeyCommitment}]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.Insts.CoreCmpEq : core.cmp.Eq
  ascon.commitment.KeyCommitment := {
  partialEqInst :=
    ascon.commitment.KeyCommitment.Insts.CoreCmpPartialEqKeyCommitment
  assert_fields_are_eq :=
    ascon.commitment.KeyCommitment.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ascon_vrf::ascon::commitment::{ascon_vrf::ascon::commitment::KeyCommitment}::SEED_BYTES]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.SEED_BYTES : Std.Usize := 16#usize

/-- [ascon_vrf::ascon::commitment::{ascon_vrf::ascon::commitment::KeyCommitment}::BYTES]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.BYTES : Result Std.Usize := do
  let i ← ascon.state.STATE_BYTES
  ascon.commitment.KeyCommitment.SEED_BYTES + i

/-- [ascon_vrf::ascon::commitment::{ascon_vrf::ascon::commitment::KeyCommitment}::SECOND]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.SECOND : Result Std.Usize := do
  let i ← ascon.commitment.HALF_BYTES
  ascon.commitment.KeyCommitment.SEED_BYTES + i

/-- [ascon_vrf::ascon::commitment::row_product]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.row_product
  (row : Array Std.U64 4#usize) (key : Array Std.U64 4#usize) :
  Result Std.U8
  := do
  let i ← Array.index_usize row 0#usize
  let i1 ← Array.index_usize key 0#usize
  let i2 ← lift (i &&& i1)
  let i3 ← Array.index_usize row 1#usize
  let i4 ← Array.index_usize key 1#usize
  let i5 ← lift (i3 &&& i4)
  let i6 ← lift (i2 ^^^ i5)
  let i7 ← Array.index_usize row 2#usize
  let i8 ← Array.index_usize key 2#usize
  let i9 ← lift (i7 &&& i8)
  let i10 ← lift (i6 ^^^ i9)
  let i11 ← Array.index_usize row 3#usize
  let i12 ← Array.index_usize key 3#usize
  let i13 ← lift (i11 &&& i12)
  let terms ← lift (i10 ^^^ i13)
  let i14 ← core.num.U64.count_ones terms
  let i15 ← i14 % 2#u32
  ok (UScalar.cast .U8 i15)

/-- [ascon_vrf::ascon::commitment::draw_matrix]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.commitment.draw_matrix_loop.body
  (blocks : alloc.vec.Vec primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let i1 ← 2#usize * i
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        primitives.backend.chosen.Block) blocks i1
    let low ← primitives.backend.chosen.Block.bits b
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        primitives.backend.chosen.Block) blocks i3
    let high ← primitives.backend.chosen.Block.bits b1
    let i4 ← lift (UScalar.cast .U64 low)
    let i5 ← low >>> 64#i32
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← lift (UScalar.cast .U64 high)
    let i8 ← high >>> 64#i32
    let i9 ← lift (UScalar.cast .U64 i8)
    let rows1 ←
      alloc.vec.Vec.push rows (Array.make 4#usize [ i4, i6, i7, i9 ] : Array
        Std.U64 4#usize)
    ok (cont (iter1, rows1))

/-- [ascon_vrf::ascon::commitment::draw_matrix]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.commitment.draw_matrix_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 4#usize))
  (blocks : alloc.vec.Vec primitives.backend.chosen.Block) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, rows1) => ascon.commitment.draw_matrix_loop.body blocks iter1
      rows1)
    (iter, rows)

/-- [ascon_vrf::ascon::commitment::draw_matrix]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.draw_matrix
  (matrix_key : Array Std.U8 32#usize)
  (rows : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let a ← oracle.aes256 matrix_key
  let i ← ascon.commitment.HALF_ROWS
  let i1 ← 2#usize * i
  let blocks ← oracle.keystream a 0#u128 i1
  let i2 ← ascon.commitment.HALF_ROWS
  ascon.commitment.draw_matrix_loop { start := 0#usize, «end» := i2 } rows
    blocks

/-- [ascon_vrf::ascon::commitment::add_product]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.commitment.add_product_loop.body
  («at» : Std.Usize) (key : Array Std.U64 4#usize)
  (rows : alloc.vec.Vec (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 56#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    56#usize)) (Array Std.U8 56#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        4#usize)) rows i
    let i1 ← ascon.commitment.row_product a key
    let i2 ← i % 8#usize
    let i3 ← i1 <<< i2
    let i4 ← i / 8#usize
    let i5 ← «at» + i4
    let i6 ← Array.index_usize bytes i5
    let i7 ← lift (i6 ^^^ i3)
    let a1 ← Array.update bytes i5 i7
    ok (cont (iter1, a1))

/-- [ascon_vrf::ascon::commitment::add_product]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.commitment.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 56#usize)
  («at» : Std.Usize) (key : Array Std.U64 4#usize)
  (rows : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (Array Std.U8 56#usize)
  := do
  loop
    (fun (iter1, bytes1) => ascon.commitment.add_product_loop.body «at» key
      rows iter1 bytes1)
    (iter, bytes)

/-- [ascon_vrf::ascon::commitment::add_product]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.add_product
  (bytes : Array Std.U8 56#usize) («at» : Std.Usize)
  (matrix_key : Array Std.U8 32#usize) (key : Array Std.U64 4#usize) :
  Result (Array Std.U8 56#usize)
  := do
  let i ← ascon.commitment.HALF_ROWS
  let rows := alloc.vec.Vec.with_capacity (Array Std.U64 4#usize) i
  let rows1 ← ascon.commitment.draw_matrix matrix_key rows
  let i1 ← ascon.commitment.HALF_ROWS
  ascon.commitment.add_product_loop { start := 0#usize, «end» := i1 } bytes
    «at» key rows1

/-- [ascon_vrf::ascon::commitment::{ascon_vrf::ascon::commitment::KeyCommitment}::new]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.new
  (seed : Array Std.U8 16#usize) (key : ascon.function.Key) :
  Result ascon.commitment.KeyCommitment
  := do
  let s ← lift (Array.to_slice seed)
  let a ← oracle.key_point s
  let s1 ← lift (Array.to_slice a)
  let point ← ascon.state.load_state s1 0#usize
  let s2 ← ascon.function.Key.middle_state key point
  let s3 ←
    vrf_primitives.ascon.State.forwards vrf_primitives.U64.Insts.Vrf_primitivesAsconLane s2
      6#usize 11#usize
  let z ← ascon.state.state_bytes s3
  let bytes := Array.repeat 56#usize 0#u8
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := ascon.commitment.KeyCommitment.SEED_BYTES }
  let s5 ← lift (Array.to_slice seed)
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
  let bytes1 := index_mut_back s6
  let (s7, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) bytes1
      { start := ascon.commitment.KeyCommitment.SEED_BYTES }
  let s8 ← lift (Array.to_slice z)
  let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
  let s10 ← lift (Array.to_slice seed)
  let matrix_key ← oracle.first_matrix s10
  let bytes2 := index_mut_back1 s9
  let a1 ← ascon.function.Key.lifted key
  let bytes3 ←
    ascon.commitment.add_product bytes2
      ascon.commitment.KeyCommitment.SEED_BYTES matrix_key a1
  let i ← ascon.commitment.KeyCommitment.SECOND
  let s11 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes3
      { «end» := i }
  let matrix_key1 ← oracle.second_matrix s11
  let a2 ← ascon.function.Key.lifted key
  let i1 ← ascon.commitment.KeyCommitment.SECOND
  let bytes4 ← ascon.commitment.add_product bytes3 i1 matrix_key1 a2
  ok bytes4

/-- [ascon_vrf::ascon::commitment::{ascon_vrf::ascon::commitment::KeyCommitment}::seed]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.seed
  (self : ascon.commitment.KeyCommitment) : Result (Slice Std.U8) := do
  core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self
    { «end» := ascon.commitment.KeyCommitment.SEED_BYTES }

/-- [ascon_vrf::ascon::commitment::{ascon_vrf::ascon::commitment::KeyCommitment}::point]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.point
  (self : ascon.commitment.KeyCommitment) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  let s ← ascon.commitment.KeyCommitment.seed self
  let a ← oracle.key_point s
  let s1 ← lift (Array.to_slice a)
  ascon.state.load_state s1 0#usize

/-- [ascon_vrf::ascon::commitment::{ascon_vrf::ascon::commitment::KeyCommitment}::masked_state]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.masked_state
  (self : ascon.commitment.KeyCommitment) :
  Result (vrf_primitives.ascon.State Std.U64)
  := do
  let s ← lift (Array.to_slice self)
  ascon.state.load_state s ascon.commitment.KeyCommitment.SEED_BYTES

/-- [ascon_vrf::ascon::commitment::{ascon_vrf::ascon::commitment::KeyCommitment}::matrix]:
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
def _root_.ascon_vrf.ascon.commitment.KeyCommitment.matrix
  (self : ascon.commitment.KeyCommitment) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let i ← ascon.commitment.HALF_ROWS
  let i1 ← 2#usize * i
  let rows := alloc.vec.Vec.with_capacity (Array Std.U64 4#usize) i1
  let s ← ascon.commitment.KeyCommitment.seed self
  let a ← oracle.first_matrix s
  let rows1 ← ascon.commitment.draw_matrix a rows
  let i2 ← ascon.commitment.KeyCommitment.SECOND
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self
      { «end» := i2 }
  let a1 ← oracle.second_matrix s1
  ascon.commitment.draw_matrix a1 rows1

end ascon_vrf
