-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Tables
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::coder::TOTAL]
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.coder.TOTAL : Std.U32 := 65536#u32

/-- [lattice_vrf::coder::DIGITS]
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.coder.DIGITS : Std.Usize := 426#usize

/-- [lattice_vrf::coder::hint_table]:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
def _root_.lattice_vrf.coder.hint_table
  (bucket : Std.Usize) : Result (Array Std.U32 3#usize) := do
  let i ← Array.index_usize tables.HINT_FREQUENCIES bucket
  let i1 ← coder.TOTAL - i
  ok (Array.make 3#usize [ 0#u32, i1, coder.TOTAL ])

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::new]: loop body 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.coder.Decoder.new_loop.body
  (body : Array Std.U8 852#usize) (iter : core.ops.range.Range Std.Usize)
  (digits : Array Std.U16 426#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    426#usize)) (Array Std.U16 426#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize body i1
    let i3 ← lift (UScalar.cast .U16 i2)
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Array.index_usize body i5
    let i7 ← lift (UScalar.cast .U16 i6)
    let i8 ← 256#u16 * i7
    let i9 ← i3 + i8
    let a ← Array.update digits i i9
    ok (cont (iter1, a))

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::new]: loop 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop]
def _root_.lattice_vrf.coder.Decoder.new_loop
  (iter : core.ops.range.Range Std.Usize) (body : Array Std.U8 852#usize)
  (digits : Array Std.U16 426#usize) :
  Result (Array Std.U16 426#usize)
  := do
  loop
    (fun (iter1, digits1) => coder.Decoder.new_loop.body body iter1 digits1)
    (iter, digits)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::new]:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
def _root_.lattice_vrf.coder.Decoder.new
  (body : Array Std.U8 852#usize) : Result coder.Decoder := do
  let digits := Array.repeat 426#usize 0#u16
  let digits1 ←
    coder.Decoder.new_loop { start := 0#usize, «end» := coder.DIGITS } body
      digits
  ok { digits := digits1 }

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::read]: loop body 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.coder.Decoder.read_loop0.body
  (table : Slice Std.U32) (point : Std.U32) (symbol : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← symbol + 1#usize
  let i1 ← Slice.index_usize table i
  if i1 <= point
  then let symbol1 ← symbol + 1#usize
       ok (cont symbol1)
  else ok (done symbol)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::read]: loop 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop]
def _root_.lattice_vrf.coder.Decoder.read_loop0
  (table : Slice Std.U32) (point : Std.U32) (symbol : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun symbol1 => coder.Decoder.read_loop0.body table point symbol1)
    symbol

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::read]: loop body 1:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.coder.Decoder.read_loop1.body
  (a : Array Std.U16 426#usize) (frequency : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (carry : Std.U32)
  (next : Array Std.U16 426#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × (Array
    Std.U16 426#usize)) (Std.U32 × (Array Std.U16 426#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (carry, next))
  | some i =>
    let i1 ← i + 1#usize
    let i2 ← Array.index_usize a i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i3 * frequency
    let sum ← i4 + carry
    let i5 ← lift (UScalar.cast .U16 sum)
    let a1 ← Array.update next i i5
    let carry1 ← sum / coder.TOTAL
    ok (cont (iter1, carry1, a1))

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::read]: loop 1:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop]
def _root_.lattice_vrf.coder.Decoder.read_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U16 426#usize)
  (frequency : Std.U32) (carry : Std.U32) (next : Array Std.U16 426#usize) :
  Result (Std.U32 × (Array Std.U16 426#usize))
  := do
  loop
    (fun (iter1, carry1, next1) => coder.Decoder.read_loop1.body a frequency
      iter1 carry1 next1)
    (iter, carry, next)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::read]:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
def _root_.lattice_vrf.coder.Decoder.read
  (self : coder.Decoder) (table : Slice Std.U32) :
  Result (Std.Usize × coder.Decoder)
  := do
  let i ← Array.index_usize self.digits 0#usize
  let point ← lift (UScalar.cast .U32 i)
  let symbol ← coder.Decoder.read_loop0 table point 0#usize
  let i1 ← symbol + 1#usize
  let i2 ← Slice.index_usize table i1
  let i3 ← Slice.index_usize table symbol
  let frequency ← i2 - i3
  let i4 ← Slice.index_usize table symbol
  let carry ← point - i4
  let next := Array.repeat 426#usize 0#u16
  let i5 ← coder.DIGITS - 1#usize
  let (carry1, next1) ←
    coder.Decoder.read_loop1 { start := 0#usize, «end» := i5 } self.digits
      frequency carry next
  let i6 ← coder.DIGITS - 1#usize
  let i7 ← lift (UScalar.cast .U16 carry1)
  let next2 ← Array.update next1 i6 i7
  ok (symbol, { digits := next2 })

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::is_exhausted]: loop body 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.coder.Decoder.is_exhausted_loop.body
  (self : coder.Decoder) (iter : core.ops.range.Range Std.Usize)
  (all : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← Array.index_usize self.digits i
    let all1 ← lift (all ||| i1)
    ok (cont (iter1, all1))

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::is_exhausted]: loop 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop]
def _root_.lattice_vrf.coder.Decoder.is_exhausted_loop
  (iter : core.ops.range.Range Std.Usize) (self : coder.Decoder)
  (all : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, all1) => coder.Decoder.is_exhausted_loop.body self iter1 all1)
    (iter, all)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Decoder}::is_exhausted]:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
def _root_.lattice_vrf.coder.Decoder.is_exhausted (self : coder.Decoder) : Result Bool := do
  let all ←
    coder.Decoder.is_exhausted_loop { start := 0#usize, «end» := coder.DIGITS }
      self 0#u16
  ok (all = 0#u16)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Encoder}::new]:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
def _root_.lattice_vrf.coder.Encoder.new : Result coder.Encoder := do
  ok { symbols := (alloc.vec.Vec.new coder.Interval) }

/-- [lattice_vrf::coder::{lattice_vrf::coder::Encoder}::write]:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
def _root_.lattice_vrf.coder.Encoder.write
  (self : coder.Encoder) (table : Slice Std.U32) (symbol : Std.Usize) :
  Result coder.Encoder
  := do
  let start ← Slice.index_usize table symbol
  let i ← symbol + 1#usize
  let i1 ← Slice.index_usize table i
  let frequency ← i1 - start
  let v ←
    alloc.vec.Vec.push self.symbols ({ start, frequency } : coder.Interval)
  ok { symbols := v }

/-- [lattice_vrf::coder::prepend]: loop body 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.coder.prepend_loop.body
  (digits : Array Std.U16 426#usize) (i : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (remainder : Std.U32)
  (next : Array Std.U16 426#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × (Array
    Std.U16 426#usize)) (Std.U32 × (Array Std.U16 426#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (remainder, next))
  | some i1 =>
    let i2 ← remainder * coder.TOTAL
    let i3 ← coder.DIGITS - 1#usize
    let i4 ← i3 - i1
    let i5 ← Array.index_usize digits i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let dividend ← i2 + i6
    let i7 ← dividend / i
    let i8 ← coder.DIGITS - i1
    let i9 ← lift (UScalar.cast .U16 i7)
    let a ← Array.update next i8 i9
    let remainder1 ← dividend % i
    ok (cont (iter1, remainder1, a))

/-- [lattice_vrf::coder::prepend]: loop 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop]
def _root_.lattice_vrf.coder.prepend_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Array Std.U16 426#usize)
  (i : Std.U32) (remainder : Std.U32) (next : Array Std.U16 426#usize) :
  Result (Std.U32 × (Array Std.U16 426#usize))
  := do
  loop
    (fun (iter1, remainder1, next1) => coder.prepend_loop.body digits i iter1
      remainder1 next1)
    (iter, remainder, next)

/-- [lattice_vrf::coder::prepend]:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
def _root_.lattice_vrf.coder.prepend
  (digits : Array Std.U16 426#usize) (symbol : coder.Interval) :
  Result (Bool × (Array Std.U16 426#usize))
  := do
  let i ← coder.DIGITS - 1#usize
  let i1 ← Array.index_usize digits i
  let remainder ← lift (UScalar.cast .U32 i1)
  if remainder >= symbol.frequency
  then ok (false, digits)
  else
    let next := Array.repeat 426#usize 0#u16
    let (remainder1, next1) ←
      coder.prepend_loop { start := 1#usize, «end» := coder.DIGITS } digits
        symbol.frequency remainder next
    let i2 ← symbol.start + remainder1
    let i3 ← lift (UScalar.cast .U16 i2)
    let next2 ← Array.update next1 0#usize i3
    ok (true, next2)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Encoder}::finish]: loop body 1:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.coder.Encoder.finish_loop0_loop0.body
  (digits : Array Std.U16 426#usize) (iter : core.ops.range.Range Std.Usize)
  (body : Array Std.U8 852#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    852#usize)) (Array Std.U8 852#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some i =>
    let i1 ← Array.index_usize digits i
    let i2 ← 2#usize * i
    let i3 ← lift (UScalar.cast .U8 i1)
    let body1 ← Array.update body i2 i3
    let i4 ← Array.index_usize digits i
    let i5 ← i4 / 256#u16
    let i6 ← 2#usize * i
    let i7 ← i6 + 1#usize
    let i8 ← lift (UScalar.cast .U8 i5)
    let a ← Array.update body1 i7 i8
    ok (cont (iter1, a))

/-- [lattice_vrf::coder::{lattice_vrf::coder::Encoder}::finish]: loop 1:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop]
def _root_.lattice_vrf.coder.Encoder.finish_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (digits : Array Std.U16 426#usize)
  (body : Array Std.U8 852#usize) :
  Result (Array Std.U8 852#usize)
  := do
  loop
    (fun (iter1, body1) => coder.Encoder.finish_loop0_loop0.body digits iter1
      body1)
    (iter, body)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Encoder}::finish]: loop body 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.coder.Encoder.finish_loop0.body
  (v : alloc.vec.Vec coder.Interval) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (digits : Array Std.U16 426#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    426#usize)) (Option (Array Std.U8 852#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let body := Array.repeat 852#usize 0#u8
    let body1 ←
      coder.Encoder.finish_loop0_loop0
        { start := 0#usize, «end» := coder.DIGITS } digits body
    ok (done (some body1))
  | some i =>
    let i1 ← count - 1#usize
    let i2 ← i1 - i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coder.Interval) v i2
    let (b, digits1) ← coder.prepend digits i3
    if b
    then ok (cont (iter1, digits1))
    else ok (done none)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Encoder}::finish]: loop 0:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
@[rust_loop]
def _root_.lattice_vrf.coder.Encoder.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec coder.Interval)
  (digits : Array Std.U16 426#usize) (count : Std.Usize) :
  Result (Option (Array Std.U8 852#usize))
  := do
  loop
    (fun (iter1, digits1) => coder.Encoder.finish_loop0.body v count iter1
      digits1)
    (iter, digits)

/-- [lattice_vrf::coder::{lattice_vrf::coder::Encoder}::finish]:
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
def _root_.lattice_vrf.coder.Encoder.finish
  (self : coder.Encoder) : Result (Option (Array Std.U8 852#usize)) := do
  let digits := Array.repeat 426#usize 0#u16
  let count := alloc.vec.Vec.len self.symbols
  coder.Encoder.finish_loop0 { start := 0#usize, «end» := count } self.symbols
    digits count

end lattice_vrf
