-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::put]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.bits.Bits.put_loop.body
  {WORDS : Std.Usize} (start : Std.Usize) (word : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : primitives.bits.Bits WORDS) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (primitives.bits.Bits
    WORDS)) (primitives.bits.Bits WORDS))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← word >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← start + i
    let i4 ← i3 % 64#usize
    let i5 ← i2 <<< i4
    let i6 ← start + i
    let i7 ← i6 / 64#usize
    let i8 ← Array.index_usize self i7
    let i9 ← lift (i8 ||| i5)
    let a ← Array.update self i7 i9
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::put]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.bits.Bits.put_loop
  {WORDS : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : primitives.bits.Bits WORDS) (start : Std.Usize) (word : Std.U64) :
  Result (primitives.bits.Bits WORDS)
  := do
  loop
    (fun (iter1, self1) => primitives.bits.Bits.put_loop.body start word iter1
      self1)
    (iter, self)

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::put]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.Bits.put
  {WORDS : Std.Usize} (self : primitives.bits.Bits WORDS) (start : Std.Usize)
  (len : Std.Usize) (word : Std.U64) :
  Result (primitives.bits.Bits WORDS)
  := do
  primitives.bits.Bits.put_loop { start := 0#usize, «end» := len } self start
    word

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::zero]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.Bits.zero
  (WORDS : Std.Usize) : Result (primitives.bits.Bits WORDS) := do
  let a := Array.repeat WORDS 0#u64
  ok a

/-- [ascon_ring_vrf::primitives::bits::read]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.bits.read_loop.body
  (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some i =>
    let i1 ← start + i
    let i2 ← i1 / 8#usize
    let i3 ← Slice.index_usize bytes i2
    let i4 ← start + i
    let i5 ← i4 % 8#usize
    let i6 ← i3 >>> i5
    let i7 ← lift (i6 &&& 1#u8)
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← i8 <<< i
    let word1 ← lift (word ||| i9)
    ok (cont (iter1, word1))

/-- [ascon_ring_vrf::primitives::bits::read]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.bits.read_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => primitives.bits.read_loop.body bytes start iter1
      word1)
    (iter, word)

/-- [ascon_ring_vrf::primitives::bits::read]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.read
  (bytes : Slice Std.U8) (start : Std.Usize) (len : Std.Usize) :
  Result Std.U64
  := do
  primitives.bits.read_loop { start := 0#usize, «end» := len } bytes start
    0#u64

/-- [ascon_ring_vrf::primitives::bits::write]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.bits.write_loop.body
  (start : Std.Usize) (word : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← word >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← lift (UScalar.cast .U8 i2)
    let i4 ← start + i
    let i5 ← i4 % 8#usize
    let i6 ← i3 <<< i5
    let i7 ← start + i
    let i8 ← i7 / 8#usize
    let i9 ← Slice.index_usize bytes i8
    let i10 ← lift (i9 ||| i6)
    let s ← Slice.update bytes i8 i10
    ok (cont (iter1, s))

/-- [ascon_ring_vrf::primitives::bits::write]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.bits.write_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (word : Std.U64) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => primitives.bits.write_loop.body start word iter1
      bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::primitives::bits::write]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.write
  (bytes : Slice Std.U8) (start : Std.Usize) (len : Std.Usize) (word : Std.U64)
  :
  Result (Slice Std.U8)
  := do
  primitives.bits.write_loop { start := 0#usize, «end» := len } bytes start
    word

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::xor_assign]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.bits.Bits.xor_assign_loop.body
  {WORDS : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : primitives.bits.Bits WORDS) (other : primitives.bits.Bits WORDS) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (primitives.bits.Bits
    WORDS) × (primitives.bits.Bits WORDS)) (primitives.bits.Bits WORDS))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize other i
    let i2 ← Array.index_usize self i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update self i i3
    ok (cont (iter1, a, other))

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::xor_assign]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.bits.Bits.xor_assign_loop
  {WORDS : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : primitives.bits.Bits WORDS) (other : primitives.bits.Bits WORDS) :
  Result (primitives.bits.Bits WORDS)
  := do
  loop
    (fun (iter1, self1, other1) => primitives.bits.Bits.xor_assign_loop.body
      iter1 self1 other1)
    (iter, self, other)

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::xor_assign]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.Bits.xor_assign
  {WORDS : Std.Usize} (self : primitives.bits.Bits WORDS)
  (other : primitives.bits.Bits WORDS) :
  Result (primitives.bits.Bits WORDS)
  := do
  primitives.bits.Bits.xor_assign_loop { start := 0#usize, «end» := WORDS }
    self other

/-- [ascon_ring_vrf::primitives::bits::{impl core::clone::Clone for ascon_ring_vrf::primitives::bits::Bits<WORDS>}::clone]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.Bits.Insts.CoreCloneClone.clone
  {WORDS : Std.Usize} (self : primitives.bits.Bits WORDS) :
  Result (primitives.bits.Bits WORDS)
  := do
  ok self

/-- Trait implementation: [ascon_ring_vrf::primitives::bits::{impl core::clone::Clone for ascon_ring_vrf::primitives::bits::Bits<WORDS>}]
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.Bits.Insts.CoreCloneClone (WORDS : Std.Usize) :
  core.clone.Clone (primitives.bits.Bits WORDS) := {
  clone := primitives.bits.Bits.Insts.CoreCloneClone.clone
}

/-- [ascon_ring_vrf::primitives::bits::{impl core::default::Default for ascon_ring_vrf::primitives::bits::Bits<WORDS>}::default]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.Bits.Insts.CoreDefaultDefault.default
  (WORDS : Std.Usize) : Result (primitives.bits.Bits WORDS) := do
  primitives.bits.Bits.zero WORDS

/-- Trait implementation: [ascon_ring_vrf::primitives::bits::{impl core::default::Default for ascon_ring_vrf::primitives::bits::Bits<WORDS>}]
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.Bits.Insts.CoreDefaultDefault (WORDS : Std.Usize) :
  core.default.Default (primitives.bits.Bits WORDS) := {
  default := primitives.bits.Bits.Insts.CoreDefaultDefault.default WORDS
}

/-- Trait implementation: [ascon_ring_vrf::primitives::bits::{impl core::marker::Copy for ascon_ring_vrf::primitives::bits::Bits<WORDS>}]
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.Bits.Insts.CoreMarkerCopy (WORDS : Std.Usize) :
  core.marker.Copy (primitives.bits.Bits WORDS) := {
  cloneInst := primitives.bits.Bits.Insts.CoreCloneClone WORDS
}

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::get]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.Bits.get
  {WORDS : Std.Usize} (self : primitives.bits.Bits WORDS)
  (position : Std.Usize) :
  Result Std.U64
  := do
  let i ← position / 64#usize
  let i1 ← Array.index_usize self i
  let i2 ← position % 64#usize
  let i3 ← i1 >>> i2
  ok (i3 &&& 1#u64)

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::range]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.bits.Bits.range_loop.body
  {WORDS : Std.Usize} (self : primitives.bits.Bits WORDS) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some i =>
    let i1 ← start + i
    let i2 ← primitives.bits.Bits.get self i1
    let i3 ← i2 <<< i
    let word1 ← lift (word ||| i3)
    ok (cont (iter1, word1))

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::range]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.bits.Bits.range_loop
  {WORDS : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : primitives.bits.Bits WORDS) (start : Std.Usize) (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => primitives.bits.Bits.range_loop.body self start
      iter1 word1)
    (iter, word)

/-- [ascon_ring_vrf::primitives::bits::{ascon_ring_vrf::primitives::bits::Bits<WORDS>}::range]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.Bits.range
  {WORDS : Std.Usize} (self : primitives.bits.Bits WORDS) (start : Std.Usize)
  (len : Std.Usize) :
  Result Std.U64
  := do
  primitives.bits.Bits.range_loop { start := 0#usize, «end» := len } self start
    0#u64

/-- [ascon_ring_vrf::primitives::bits::apply_form]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.apply_form
  (form : Std.U128) (x : Std.U128) : Result Std.U64 := do
  let i ← lift (form &&& x)
  let i1 ← core.num.U128.count_ones i
  let i2 ← lift (i1 &&& 1#u32)
  ok (UScalar.cast .U64 i2)

/-- [ascon_ring_vrf::primitives::bits::read_block]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.read_block
  (bytes : Slice Std.U8) (start : Std.Usize) : Result Std.U128 := do
  let i ← primitives.bits.read bytes start 64#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← start + 64#usize
  let i3 ← primitives.bits.read bytes i2 64#usize
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← i4 <<< 64#i32
  ok (i1 ||| i5)

/-- [ascon_ring_vrf::primitives::bits::read_words]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.bits.read_words_loop.body
  {N : Std.Usize} (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 N))
    (Array Std.U64 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← start + i1
    let i3 ← primitives.bits.read bytes i2 64#usize
    let a ← Array.update words i i3
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::primitives::bits::read_words]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.bits.read_words_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) (start : Std.Usize) (words : Array Std.U64 N) :
  Result (Array Std.U64 N)
  := do
  loop
    (fun (iter1, words1) => primitives.bits.read_words_loop.body bytes start
      iter1 words1)
    (iter, words)

/-- [ascon_ring_vrf::primitives::bits::read_words]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.read_words
  (N : Std.Usize) (bytes : Slice Std.U8) (start : Std.Usize) :
  Result (Array Std.U64 N)
  := do
  let words := Array.repeat N 0#u64
  primitives.bits.read_words_loop { start := 0#usize, «end» := N } bytes start
    words

/-- [ascon_ring_vrf::primitives::bits::write_words]: loop body 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.primitives.bits.write_words_loop.body
  (start : Std.Usize) (words : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← start + i1
    let i3 ← Slice.index_usize words i
    let bytes1 ← primitives.bits.write bytes i2 64#usize i3
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::primitives::bits::write_words]: loop 0:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.primitives.bits.write_words_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (words : Slice Std.U64) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => primitives.bits.write_words_loop.body start words
      iter1 bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::primitives::bits::write_words]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.write_words
  (bytes : Slice Std.U8) (start : Std.Usize) (words : Slice Std.U64) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len words
  primitives.bits.write_words_loop { start := 0#usize, «end» := i } bytes start
    words

/-- [ascon_ring_vrf::primitives::bits::write_block]:
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
def _root_.ascon_ring_vrf.primitives.bits.write_block
  (bytes : Slice Std.U8) (start : Std.Usize) (block : Std.U128) :
  Result (Slice Std.U8)
  := do
  let i ← lift (UScalar.cast .U64 block)
  let bytes1 ← primitives.bits.write bytes start 64#usize i
  let i1 ← start + 64#usize
  let i2 ← block >>> 64#i32
  let i3 ← lift (UScalar.cast .U64 i2)
  primitives.bits.write bytes1 i1 64#usize i3

end ascon_ring_vrf
