-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Ct
import VrfRust.LatticeVrf.Funs.Pack
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.U256
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::sample::BLOCK_BYTES]
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.sample.BLOCK_BYTES : Std.Usize := 168#usize

/-- [lattice_vrf::sample::uniform]: loop body 0:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.sample.uniform_loop.body
  (i : Std.I64) (i1 : Std.Usize) (rank : Std.Usize) (size : Std.Usize)
  (stream : hash.Stream) (entries : alloc.vec.Vec (Array Std.I64 256#usize))
  (filled : Std.Usize) (tries_left : Std.Usize)
  (block : Array Std.U8 176#usize) (held : Std.Usize) (place : Std.Usize) :
  Result (ControlFlow (hash.Stream × (alloc.vec.Vec (Array Std.I64 256#usize))
    × Std.Usize × Std.Usize × (Array Std.U8 176#usize) × Std.Usize × Std.Usize)
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × hash.Stream))
  := do
  let i2 ← rank * ring.DEGREE
  if filled < i2
  then
    if tries_left > 0#usize
    then
      let (stream1, block1, held1, place1) ←
        if held = 0#usize
        then
          do
          let i3 ← sample.BLOCK_BYTES / size
          let held2 ←
            if tries_left < i3
            then ok tries_left
            else sample.BLOCK_BYTES / size
          let i4 ← held2 * size
          let (s, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
              { «end» := i4 }
          let (stream2, s1) ← hash.Stream.fill stream s
          let block2 := index_mut_back s1
          ok (stream2, block2, held2, 0#usize)
        else ok (stream, block, held, place)
      let s ← lift (Array.to_slice block1)
      let i3 ← 8#usize * place1
      let candidate ← pack.unpack s i3 i1
      let held2 ← held1 - 1#usize
      let place2 ← place1 + size
      let tries_left1 ← tries_left - 1#usize
      if candidate < i
      then
        let i4 ← filled / ring.DEGREE
        let (a, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I64 256#usize)) entries i4
        let i5 ← filled % ring.DEGREE
        let a1 ← Array.update a i5 candidate
        let filled1 ← filled + 1#usize
        let v := index_mut_back a1
        ok (cont (stream1, v, filled1, tries_left1, block1, held2, place2))
      else
        ok (cont (stream1, entries, filled, tries_left1, block1, held2,
          place2))
    else ok (done (entries, stream))
  else ok (done (entries, stream))

/-- [lattice_vrf::sample::uniform]: loop 0:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
@[rust_loop]
def _root_.lattice_vrf.sample.uniform_loop
  (stream : hash.Stream) (i : Std.I64) (i1 : Std.Usize) (rank : Std.Usize)
  (size : Std.Usize) (entries : alloc.vec.Vec (Array Std.I64 256#usize))
  (filled : Std.Usize) (tries_left : Std.Usize)
  (block : Array Std.U8 176#usize) (held : Std.Usize) (place : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × hash.Stream)
  := do
  loop
    (fun (stream1, entries1, filled1, tries_left1, block1, held1, place1) =>
      sample.uniform_loop.body i i1 rank size stream1 entries1 filled1
      tries_left1 block1 held1 place1)
    (stream, entries, filled, tries_left, block, held, place)

/-- [lattice_vrf::sample::uniform]:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
def _root_.lattice_vrf.sample.uniform
  (stream : hash.Stream) (shape : params.Shape) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × hash.Stream)
  := do
  let rank ← shape.rows * shape.columns
  let size ← core.num.Usize.div_ceil shape.bits 8#usize
  let a := Array.repeat 256#usize 0#i64
  let entries ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      rank
  let tries_left ← params.STREAM_BYTES / size
  let block := Array.repeat 176#usize 0#u8
  sample.uniform_loop stream shape.modulus shape.bits rank size entries 0#usize
    tries_left block 0#usize 0#usize

/-- [lattice_vrf::sample::PLACE_BYTES]
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.sample.PLACE_BYTES : Std.Usize := 24#usize

/-- [lattice_vrf::sample::fixed_weight]: loop body 0:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.sample.fixed_weight_loop.body
  (rank : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stream : hash.Stream) (vector : alloc.vec.Vec (Array Std.I32 256#usize))
  (weight_left : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec (Array Std.I32 256#usize)) × Std.I64) ((alloc.vec.Vec (Array
    Std.I32 256#usize)) × hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (vector, stream))
  | some i =>
    let bytes := Array.repeat 32#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
        { «end» := sample.PLACE_BYTES }
    let (stream1, s1) ← hash.Stream.fill stream s
    let bytes1 := index_mut_back s1
    let u ← u256.U256.from_le_bytes bytes1
    let i1 ← u256.U256.bits u 0#u32 1#u32
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← 2#i64 * i2
    let sign ← 1#i64 - i3
    let i4 ← rank * ring.DEGREE
    let i5 ← i4 - i
    let places_left ← lift (UScalar.cast .U64 i5)
    let u1 ← u256.U256.Insts.CoreOpsBitShrU32U256.shr u 1#u32
    let u2 ← u256.U256.Insts.CoreConvertFromU64.from places_left
    let u3 ← u256.U256.Insts.CoreOpsArithMulU256U256.mul u1 u2
    let i6 ← u256.U256.bits u3 191#u32 32#u32
    let place ← lift (UScalar.hcast .I64 i6)
    let i7 ← place - weight_left
    let nonzero ← ct.Choice.negative i7
    let i8 ← ct.Choice.select nonzero 1#i64 0#i64
    let weight_left1 ← weight_left - i8
    let i9 ← ct.Choice.select nonzero sign 0#i64
    let i10 ← i / ring.DEGREE
    let (a, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) vector i10
    let i11 ← i % ring.DEGREE
    let i12 ← lift (IScalar.cast .I32 i9)
    let a1 ← Array.update a i11 i12
    let v := index_mut_back1 a1
    ok (cont (iter1, stream1, v, weight_left1))

/-- [lattice_vrf::sample::fixed_weight]: loop 0:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
@[rust_loop]
def _root_.lattice_vrf.sample.fixed_weight_loop
  (iter : core.ops.range.Range Std.Usize) (stream : hash.Stream)
  (rank : Std.Usize) (vector : alloc.vec.Vec (Array Std.I32 256#usize))
  (weight_left : Std.I64) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × hash.Stream)
  := do
  loop
    (fun (iter1, stream1, vector1, weight_left1) =>
      sample.fixed_weight_loop.body rank iter1 stream1 vector1 weight_left1)
    (iter, stream, vector, weight_left)

/-- [lattice_vrf::sample::fixed_weight]:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
def _root_.lattice_vrf.sample.fixed_weight
  (stream : hash.Stream) (rank : Std.Usize) (weight : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × hash.Stream)
  := do
  let a := Array.repeat 256#usize 0#i32
  let vector ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      rank
  let weight_left ← lift (UScalar.hcast .I64 weight)
  let i ← rank * ring.DEGREE
  sample.fixed_weight_loop { start := 0#usize, «end» := i } stream rank vector
    weight_left

/-- [lattice_vrf::sample::ternary]: loop body 0:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.sample.ternary_loop.body
  (rank : Std.Usize) (stream : hash.Stream)
  (vector : alloc.vec.Vec (Array Std.I32 256#usize)) (filled : Std.Usize)
  (tries_left : Std.Usize) :
  Result (ControlFlow (hash.Stream × (alloc.vec.Vec (Array Std.I32 256#usize))
    × Std.Usize × Std.Usize) ((alloc.vec.Vec (Array Std.I32 256#usize)) ×
    hash.Stream))
  := do
  let i ← rank * ring.DEGREE
  if filled < i
  then
    if tries_left > 0#usize
    then
      let (s, to_slice_mut_back) ←
        lift (Array.to_slice_mut (Array.make 1#usize [ 0#u8 ]))
      let (stream1, s1) ← hash.Stream.fill stream s
      let tries_left1 ← tries_left - 1#usize
      let bytes := to_slice_mut_back s1
      let i1 ← Array.index_usize bytes 0#usize
      let byte ← lift (UScalar.hcast .I32 i1)
      let i2 ← lift (IScalar.cast .I64 byte)
      let i3 ← i2 - 255#i64
      let c ← ct.Choice.negative i3
      let b ← ct.Choice.declassify c
      if b
      then
        let i4 ← byte * 171#i32
        let third ← i4 >>> 9#i32
        let i5 ← 3#i32 * third
        let i6 ← byte - i5
        let coefficient ← i6 - 1#i32
        let i7 ← filled / ring.DEGREE
        let (a, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I32 256#usize)) vector i7
        let i8 ← filled % ring.DEGREE
        let a1 ← Array.update a i8 coefficient
        let filled1 ← filled + 1#usize
        let v := index_mut_back a1
        ok (cont (stream1, v, filled1, tries_left1))
      else ok (cont (stream1, vector, filled, tries_left1))
    else ok (done (vector, stream))
  else ok (done (vector, stream))

/-- [lattice_vrf::sample::ternary]: loop 0:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
@[rust_loop]
def _root_.lattice_vrf.sample.ternary_loop
  (stream : hash.Stream) (rank : Std.Usize)
  (vector : alloc.vec.Vec (Array Std.I32 256#usize)) (filled : Std.Usize)
  (tries_left : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × hash.Stream)
  := do
  loop
    (fun (stream1, vector1, filled1, tries_left1) => sample.ternary_loop.body
      rank stream1 vector1 filled1 tries_left1)
    (stream, vector, filled, tries_left)

/-- [lattice_vrf::sample::ternary]:
    Source: 'designs/d-lattice/rust/src/sample.rs' -/
def _root_.lattice_vrf.sample.ternary
  (stream : hash.Stream) (rank : Std.Usize) (used : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × hash.Stream)
  := do
  let a := Array.repeat 256#usize (-1)#i32
  let vector ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      rank
  let tries_left ← params.STREAM_BYTES - used
  sample.ternary_loop stream rank vector 0#usize tries_left

end lattice_vrf
