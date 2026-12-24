-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::primitives::bits::load]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.primitives.bits.load_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← 8#usize * i
    let i5 ← i3 <<< i4
    let word1 ← lift (word ||| i5)
    ok (cont (iter1, word1))

/-- [ascon_vrf::primitives::bits::load]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_vrf.primitives.bits.load_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (word : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, word1) => primitives.bits.load_loop.body bytes «at» iter1
      word1)
    (iter, word)

/-- [ascon_vrf::primitives::bits::load]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.bits.load
  (bytes : Slice Std.U8) («at» : Std.Usize) (len : Std.Usize) :
  Result Std.U128
  := do
  primitives.bits.load_loop { start := 0#usize, «end» := len } bytes «at»
    0#u128

/-- [ascon_vrf::primitives::bits::store]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
def _root_.ascon_vrf.primitives.bits.store
  (bytes : alloc.vec.Vec Std.U8) (word : Std.U128) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U128.to_le_bytes word)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := len }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s

/-- [ascon_vrf::primitives::bits::bit]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
def _root_.ascon_vrf.primitives.bits.bit
  (word : Std.U128) (index : Std.Usize) : Result Bool := do
  let i ← word >>> index
  let i1 ← lift (i &&& 1#u128)
  ok (i1 = 1#u128)

/-- [ascon_vrf::primitives::bits::mask]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
def _root_.ascon_vrf.primitives.bits.mask (bit : Bool) : Result Std.U128 := do
  let i ← lift (UScalar.cast_fromBool .U64 bit)
  let i1 ← core.num.U64.wrapping_neg i
  let i2 ← core.hint.black_box i1
  let half ← lift (UScalar.cast .U128 i2)
  let i3 ← half <<< 64#i32
  ok (i3 ||| half)

/-- [ascon_vrf::primitives::bits::combine]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.primitives.bits.combine_loop.body
  (basis : Slice Std.U128) (bits : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize basis i
    let b ← primitives.bits.bit bits i
    let i2 ← primitives.bits.mask b
    let i3 ← lift (i1 &&& i2)
    let sum1 ← lift (sum ^^^ i3)
    ok (cont (iter1, sum1))

/-- [ascon_vrf::primitives::bits::combine]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_vrf.primitives.bits.combine_loop
  (iter : core.ops.range.Range Std.Usize) (basis : Slice Std.U128)
  (bits : Std.U128) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => primitives.bits.combine_loop.body basis bits iter1
      sum1)
    (iter, sum)

/-- [ascon_vrf::primitives::bits::combine]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
def _root_.ascon_vrf.primitives.bits.combine
  (basis : Slice Std.U128) (bits : Std.U128) : Result Std.U128 := do
  let i := Slice.len basis
  primitives.bits.combine_loop { start := 0#usize, «end» := i } basis bits
    0#u128

/-- [ascon_vrf::primitives::bits::truncate]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
def _root_.ascon_vrf.primitives.bits.truncate
  (word : Std.U128) (count : Std.Usize) : Result Std.U128 := do
  let i ← 1#u128 <<< count
  let i1 ← i - 1#u128
  ok (word &&& i1)

/-- [ascon_vrf::primitives::bits::inner_product]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
def _root_.ascon_vrf.primitives.bits.inner_product
  (a : Std.U128) (b : Std.U128) : Result Bool := do
  let i ← lift (a &&& b)
  let i1 ← core.num.U128.count_ones i
  let i2 ← i1 % 2#u32
  ok (i2 = 1#u32)

/-- [ascon_vrf::primitives::bits::combine_vartime]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.primitives.bits.combine_vartime_loop.body
  (basis : Slice Std.U128) (bits : Std.U128) (sum : Std.U128) :
  Result (ControlFlow (Std.U128 × Std.U128) Std.U128)
  := do
  if bits != 0#u128
  then
    let i ← core.num.U128.trailing_zeros bits
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Slice.index_usize basis i1
    let sum1 ← lift (sum ^^^ i2)
    let i3 ← bits - 1#u128
    let bits1 ← lift (bits &&& i3)
    ok (cont (bits1, sum1))
  else ok (done sum)

/-- [ascon_vrf::primitives::bits::combine_vartime]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_vrf.primitives.bits.combine_vartime_loop
  (basis : Slice Std.U128) (bits : Std.U128) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (bits1, sum1) => primitives.bits.combine_vartime_loop.body basis bits1
      sum1)
    (bits, sum)

/-- [ascon_vrf::primitives::bits::combine_vartime]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.bits.combine_vartime
  (basis : Slice Std.U128) (bits : Std.U128) : Result Std.U128 := do
  primitives.bits.combine_vartime_loop basis bits 0#u128

/-- [ascon_vrf::primitives::bits::transpose]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.primitives.bits.transpose_loop0_loop0.body
  (left_columns : Std.U128) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Array Std.U128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    128#usize)) (Array Std.U128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some pair =>
    let i ← 2#usize * pair
    let i1 ← pair % width
    let upper ← i - i1
    let i2 ← Array.index_usize rows upper
    let i3 ← i2 >>> width
    let i4 ← upper + width
    let i5 ← Array.index_usize rows i4
    let i6 ← lift (i3 ^^^ i5)
    let swap ← lift (i6 &&& left_columns)
    let i7 ← swap <<< width
    let i8 ← Array.index_usize rows upper
    let i9 ← lift (i8 ^^^ i7)
    let rows1 ← Array.update rows upper i9
    let i10 ← upper + width
    let i11 ← Array.index_usize rows1 i10
    let i12 ← lift (i11 ^^^ swap)
    let a ← Array.update rows1 i10 i12
    ok (cont (iter1, a))

/-- [ascon_vrf::primitives::bits::transpose]: loop 1:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_vrf.primitives.bits.transpose_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : Array Std.U128 128#usize)
  (left_columns : Std.U128) (width : Std.Usize) :
  Result (Array Std.U128 128#usize)
  := do
  loop
    (fun (iter1, rows1) => primitives.bits.transpose_loop0_loop0.body
      left_columns width iter1 rows1)
    (iter, rows)

/-- [ascon_vrf::primitives::bits::transpose]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.primitives.bits.transpose_loop0.body
  (iter : core.ops.range.Range Std.I32) (rows : Array Std.U128 128#usize)
  (left_columns : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.U128
    128#usize) × Std.U128) (Array Std.U128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done rows)
  | some step =>
    let width ← 64#usize >>> step
    let i ← left_columns <<< width
    let left_columns1 ← lift (left_columns ^^^ i)
    let rows1 ←
      primitives.bits.transpose_loop0_loop0
        { start := 0#usize, «end» := 64#usize } rows left_columns1 width
    ok (cont (iter1, rows1, left_columns1))

/-- [ascon_vrf::primitives::bits::transpose]: loop 0:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_vrf.primitives.bits.transpose_loop0
  (iter : core.ops.range.Range Std.I32) (rows : Array Std.U128 128#usize)
  (left_columns : Std.U128) :
  Result (Array Std.U128 128#usize)
  := do
  loop
    (fun (iter1, rows1, left_columns1) => primitives.bits.transpose_loop0.body
      iter1 rows1 left_columns1)
    (iter, rows, left_columns)

/-- [ascon_vrf::primitives::bits::transpose]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.bits.transpose
  (rows : Array Std.U128 128#usize) : Result (Array Std.U128 128#usize) := do
  primitives.bits.transpose_loop0 { start := 0#i32, «end» := 7#i32 } rows
    core.num.U128.MAX

/-- [ascon_vrf::primitives::bits::window]:
    Source: 'designs/d-symmetric/rust/src/primitives/bits.rs' -/
def _root_.ascon_vrf.primitives.bits.window
  (words : Slice Std.U128) (start : Std.Usize) : Result Std.U128 := do
  let word ← start / 128#usize
  let shift ← start % 128#usize
  let i ← Slice.index_usize words word
  let i1 ← i >>> shift
  let i2 ← word + 1#usize
  let i3 ← Slice.index_usize words i2
  let i4 ← i3 <<< 1#i32
  let i5 ← 127#usize - shift
  let i6 ← i4 <<< i5
  ok (i1 ||| i6)

end ascon_vrf
