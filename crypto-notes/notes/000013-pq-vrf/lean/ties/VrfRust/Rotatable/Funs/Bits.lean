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

/-- [rotatable_vrf::bits::{rotatable_vrf::bits::Bit}::of]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.Bit.of
  (words : Slice Std.U64) (index : Std.Usize) : Result bits.Bit := do
  let i ← index / 64#usize
  let i1 ← Slice.index_usize words i
  let i2 ← index % 64#usize
  let i3 ← i1 >>> i2
  let i4 ← lift (i3 &&& 1#u64)
  ok i4

/-- [rotatable_vrf::bits::{rotatable_vrf::bits::Bit}::is_set]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.Bit.is_set (self : bits.Bit) : Result Bool := do
  ok (self = 1#u64)

/-- [rotatable_vrf::bits::put]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.put
  (string : Slice Std.U64) (index : Std.Usize) (bit : bits.Bit) :
  Result (Slice Std.U64)
  := do
  let i ← index % 64#usize
  let i1 ← bit <<< i
  let i2 ← index / 64#usize
  let i3 ← Slice.index_usize string i2
  let i4 ← lift (i3 ^^^ i1)
  Slice.update string i2 i4

/-- [rotatable_vrf::bits::put_all]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.bits.put_all_loop.body
  (start : Std.Usize) (other : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (string : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done string)
  | some i =>
    let i1 ← start + i
    let b ← bits.Bit.of other i
    let string1 ← bits.put string i1 b
    ok (cont (iter1, string1))

/-- [rotatable_vrf::bits::put_all]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.bits.put_all_loop
  (iter : core.ops.range.Range Std.Usize) (string : Slice Std.U64)
  (start : Std.Usize) (other : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, string1) => bits.put_all_loop.body start other iter1 string1)
    (iter, string)

/-- [rotatable_vrf::bits::put_all]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[reducible]
def _root_.rotatable_vrf.bits.put_all
  (string : Slice Std.U64) (start : Std.Usize) (other : Slice Std.U64)
  (count : Std.Usize) :
  Result (Slice Std.U64)
  := do
  bits.put_all_loop { start := 0#usize, «end» := count } string start other

/-- [rotatable_vrf::bits::{rotatable_vrf::bits::Bit}::mask]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.Bit.mask (self : bits.Bit) : Result Std.U64 := do
  let i ← core.num.U64.wrapping_neg self
  core.hint.black_box i

/-- [rotatable_vrf::bits::{rotatable_vrf::bits::Bit}::of_number]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.Bit.of_number
  (number : Std.U128) (index : Std.Usize) : Result bits.Bit := do
  let i ← number >>> index
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (i1 &&& 1#u64)
  ok i2

/-- [rotatable_vrf::bits::{rotatable_vrf::bits::Bit}::dot]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.bits.Bit.dot_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← 1#usize <<< i
    let i2 ← x >>> i1
    let x1 ← lift (x ^^^ i2)
    ok (cont (iter1, x1))

/-- [rotatable_vrf::bits::{rotatable_vrf::bits::Bit}::dot]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.bits.Bit.dot_loop
  (iter : core.ops.range.Range Std.Usize) (x : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, x1) => bits.Bit.dot_loop.body iter1 x1)
    (iter, x)

/-- [rotatable_vrf::bits::{rotatable_vrf::bits::Bit}::dot]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.Bit.dot (a : Std.U128) (b : Std.U128) : Result bits.Bit := do
  let x ← lift (a &&& b)
  let x1 ← bits.Bit.dot_loop { start := 0#usize, «end» := 7#usize } x
  let i ← lift (UScalar.cast .U64 x1)
  let i1 ← lift (i &&& 1#u64)
  ok i1

/-- [rotatable_vrf::bits::words]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.words (len : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil len 64#usize

/-- [rotatable_vrf::bits::zeros]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.zeros (len : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  let i ← bits.words len
  alloc.vec.from_elem core.clone.CloneU64 0#u64 i

/-- [rotatable_vrf::bits::add]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.bits.add_loop.body
  (other : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (string : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done string)
  | some i =>
    let i1 ← Slice.index_usize other i
    let i2 ← Slice.index_usize string i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update string i i3
    ok (cont (iter1, s))

/-- [rotatable_vrf::bits::add]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.bits.add_loop
  (iter : core.ops.range.Range Std.Usize) (other : Slice Std.U64)
  (string : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, string1) => bits.add_loop.body other iter1 string1)
    (iter, string)

/-- [rotatable_vrf::bits::add]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.add
  (string : Slice Std.U64) (other : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len other
  let (string1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) string
      { «end» := i }
  let i1 := Slice.len other
  let string2 ← bits.add_loop { start := 0#usize, «end» := i1 } other string1
  ok (index_mut_back string2)

/-- [rotatable_vrf::bits::cut]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.cut
  (string : Slice Std.U64) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← bits.words len
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) string { «end» := i }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let i1 ← len % 64#usize
  if i1 != 0#usize
  then
    let i2 ← len % 64#usize
    let i3 ← 1#u64 <<< i2
    let i4 ← i3 - 1#u64
    let i5 ← len / 64#usize
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i5
    let i7 ← lift (i6 &&& i4)
    ok (index_mut_back i7)
  else ok out

/-- [rotatable_vrf::bits::read]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.bits.read_loop.body
  (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← start + i
    let i2 ← i1 / 8#usize
    let i3 ← Slice.index_usize bytes i2
    let i4 ← start + i
    let i5 ← i4 % 8#usize
    let byte ← i3 >>> i5
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i6 ← lift (UScalar.cast .U64 byte)
    let i7 ← lift (i6 &&& 1#u64)
    let s1 ← bits.put s i i7
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [rotatable_vrf::bits::read]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.bits.read_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => bits.read_loop.body bytes start iter1 out1)
    (iter, out)

/-- [rotatable_vrf::bits::read]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.read
  (bytes : Slice Std.U8) (start : Std.Usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← bits.zeros len
  bits.read_loop { start := 0#usize, «end» := len } bytes start out

/-- [rotatable_vrf::bits::write]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.bits.write_loop.body
  (string : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Slice.index_usize string i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [rotatable_vrf::bits::write]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.bits.write_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (string : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => bits.write_loop.body string iter1 out1)
    (iter, out)

/-- [rotatable_vrf::bits::write]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
@[reducible]
def _root_.rotatable_vrf.bits.write
  (out : alloc.vec.Vec Std.U8) (string : Slice Std.U64) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  bits.write_loop { start := 0#usize, «end» := count } out string

/-- [rotatable_vrf::bits::take]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.take
  (N : Std.Usize) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + N
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [rotatable_vrf::bits::load]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.load (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let a ← bits.take 8#usize bytes «at»
  ok (core.num.U64.from_le_bytes a)

/-- [rotatable_vrf::bits::load_number]:
    Source: 'designs/d-sys-transparency/rust/src/bits.rs' -/
def _root_.rotatable_vrf.bits.load_number
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U128 := do
  let a ← bits.take 16#usize bytes «at»
  ok (core.num.U128.from_le_bytes a)

end rotatable_vrf
