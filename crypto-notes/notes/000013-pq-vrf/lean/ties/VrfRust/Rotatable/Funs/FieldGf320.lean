-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.Bits
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::bit]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
def _root_.rotatable_vrf.field.gf320.Gf320.bit
  (self : field.gf320.Gf320) (index : Std.Usize) : Result bits.Bit := do
  let s ← lift (Array.to_slice self)
  bits.Bit.of s index

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::BITS]
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.field.gf320.Gf320.BITS : Std.Usize := 320#usize

/-- [rotatable_vrf::field::gf320::add_product]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
def _root_.rotatable_vrf.field.gf320.add_product
  (wide : Array Std.U64 10#usize) («at» : Std.Usize) (a : Std.U64)
  (b : Std.U64) :
  Result (Array Std.U64 10#usize)
  := do
  let product ← arch.poly.clmul a b
  let i ← lift (UScalar.cast .U64 product)
  let i1 ← Array.index_usize wide «at»
  let i2 ← lift (i1 ^^^ i)
  let wide1 ← Array.update wide «at» i2
  let i3 ← product >>> 64#i32
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← «at» + 1#usize
  let i6 ← Array.index_usize wide1 i5
  let i7 ← lift (i6 ^^^ i4)
  Array.update wide1 i5 i7

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::mul]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf320.Gf320.mul_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : field.gf320.Gf320) (other : field.gf320.Gf320)
  (wide : Array Std.U64 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.gf320.Gf320 ×
    field.gf320.Gf320 × (Array Std.U64 10#usize)) (field.gf320.Gf320 ×
    field.gf320.Gf320 × (Array Std.U64 10#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, other, wide))
  | some j =>
    let i1 ← i + j
    let i2 ← Array.index_usize self i
    let i3 ← Array.index_usize other j
    let wide1 ← field.gf320.add_product wide i1 i2 i3
    ok (cont (iter1, self, other, wide1))

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::mul]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf320.Gf320.mul_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : field.gf320.Gf320)
  (other : field.gf320.Gf320) (wide : Array Std.U64 10#usize) (i : Std.Usize) :
  Result (field.gf320.Gf320 × field.gf320.Gf320 × (Array Std.U64 10#usize))
  := do
  loop
    (fun (iter1, self1, other1, wide1) =>
      field.gf320.Gf320.mul_loop0_loop0.body i iter1 self1 other1 wide1)
    (iter, self, other, wide)

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::mul]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf320.Gf320.mul_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : field.gf320.Gf320)
  (other : field.gf320.Gf320) (wide : Array Std.U64 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.gf320.Gf320 ×
    field.gf320.Gf320 × (Array Std.U64 10#usize)) (Array Std.U64 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let (self1, other1, wide1) ←
      field.gf320.Gf320.mul_loop0_loop0 { start := 0#usize, «end» := 5#usize }
        self other wide i
    ok (cont (iter1, self1, other1, wide1))

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::mul]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf320.Gf320.mul_loop0
  (iter : core.ops.range.Range Std.Usize) (self : field.gf320.Gf320)
  (other : field.gf320.Gf320) (wide : Array Std.U64 10#usize) :
  Result (Array Std.U64 10#usize)
  := do
  loop
    (fun (iter1, self1, other1, wide1) => field.gf320.Gf320.mul_loop0.body
      iter1 self1 other1 wide1)
    (iter, self, other, wide)

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::mul]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf320.Gf320.mul_loop1.body
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U64 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    10#usize)) (Array Std.U64 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let i1 ← 9#usize - i
    let overflow ← Array.index_usize wide i1
    let i2 ← 4#usize - i
    let wide1 ← field.gf320.add_product wide i2 overflow 27#u64
    ok (cont (iter1, wide1))

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::mul]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf320.Gf320.mul_loop1
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U64 10#usize) :
  Result (Array Std.U64 10#usize)
  := do
  loop
    (fun (iter1, wide1) => field.gf320.Gf320.mul_loop1.body iter1 wide1)
    (iter, wide)

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::mul]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
def _root_.rotatable_vrf.field.gf320.Gf320.mul
  (self : field.gf320.Gf320) (other : field.gf320.Gf320) :
  Result field.gf320.Gf320
  := do
  let wide := Array.repeat 10#usize 0#u64
  let wide1 ←
    field.gf320.Gf320.mul_loop0 { start := 0#usize, «end» := 5#usize } self
      other wide
  let wide2 ←
    field.gf320.Gf320.mul_loop1 { start := 0#usize, «end» := 5#usize } wide1
  let i ← Array.index_usize wide2 0#usize
  let i1 ← Array.index_usize wide2 1#usize
  let i2 ← Array.index_usize wide2 2#usize
  let i3 ← Array.index_usize wide2 3#usize
  let i4 ← Array.index_usize wide2 4#usize
  ok (Array.make 5#usize [ i, i1, i2, i3, i4 ])

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::add]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf320.Gf320.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.gf320.Gf320)
  (other : field.gf320.Gf320) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.gf320.Gf320 ×
    field.gf320.Gf320) field.gf320.Gf320)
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

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::add]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf320.Gf320.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.gf320.Gf320)
  (other : field.gf320.Gf320) :
  Result field.gf320.Gf320
  := do
  loop
    (fun (iter1, self1, other1) => field.gf320.Gf320.add_loop.body iter1 self1
      other1)
    (iter, self, other)

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::add]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[reducible]
def _root_.rotatable_vrf.field.gf320.Gf320.add
  (self : field.gf320.Gf320) (other : field.gf320.Gf320) :
  Result field.gf320.Gf320
  := do
  field.gf320.Gf320.add_loop { start := 0#usize, «end» := 5#usize } self other

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::BYTES]
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.field.gf320.Gf320.BYTES : Std.Usize := 40#usize

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::to_bytes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf320.Gf320.to_bytes_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.gf320.Gf320)
  (bytes : Array Std.U8 40#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.gf320.Gf320 ×
    (Array Std.U8 40#usize)) (Array Std.U8 40#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Array.index_usize self i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let a ← Array.update bytes i i6
    ok (cont (iter1, self, a))

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::to_bytes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf320.Gf320.to_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.gf320.Gf320)
  (bytes : Array Std.U8 40#usize) :
  Result (Array Std.U8 40#usize)
  := do
  loop
    (fun (iter1, self1, bytes1) => field.gf320.Gf320.to_bytes_loop.body iter1
      self1 bytes1)
    (iter, self, bytes)

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::to_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
def _root_.rotatable_vrf.field.gf320.Gf320.to_bytes
  (self : field.gf320.Gf320) : Result (Array Std.U8 40#usize) := do
  let bytes := Array.repeat 40#usize 0#u8
  field.gf320.Gf320.to_bytes_loop
    { start := 0#usize, «end» := field.gf320.Gf320.BYTES } self bytes

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::from_bytes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf320.Gf320.from_bytes_loop.body
  (bytes : Array Std.U8 40#usize) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let s ← lift (Array.to_slice bytes)
    let i1 ← 8#usize * i
    let i2 ← bits.load s i1
    let a ← Array.update words i i2
    ok (cont (iter1, a))

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::from_bytes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf320.Gf320.from_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 40#usize)
  (words : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, words1) => field.gf320.Gf320.from_bytes_loop.body bytes iter1
      words1)
    (iter, words)

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::from_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
def _root_.rotatable_vrf.field.gf320.Gf320.from_bytes
  (bytes : Array Std.U8 40#usize) : Result field.gf320.Gf320 := do
  let words := Array.repeat 5#usize 0#u64
  let words1 ←
    field.gf320.Gf320.from_bytes_loop { start := 0#usize, «end» := 5#usize }
      bytes words
  ok words1

/-- [rotatable_vrf::field::gf320::{impl core::clone::Clone for rotatable_vrf::field::gf320::Gf320}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
def _root_.rotatable_vrf.field.gf320.Gf320.Insts.CoreCloneClone.clone
  (self : field.gf320.Gf320) : Result field.gf320.Gf320 := do
  ok self

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::is_zero]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
def _root_.rotatable_vrf.field.gf320.Gf320.is_zero (self : field.gf320.Gf320) : Result Bool := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize self 1#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize self 2#usize
  let i4 ← lift (i2 ||| i3)
  let i5 ← Array.index_usize self 3#usize
  let i6 ← lift (i4 ||| i5)
  let i7 ← Array.index_usize self 4#usize
  let i8 ← lift (i6 ||| i7)
  ok (i8 = 0#u64)

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::invert]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf320.Gf320.invert_loop.body
  (iter : core.ops.range.Range Std.Usize) (square : field.gf320.Gf320)
  (result : field.gf320.Gf320) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.gf320.Gf320 ×
    field.gf320.Gf320) field.gf320.Gf320)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done result)
  | some _ =>
    let square1 ← field.gf320.Gf320.mul square square
    let result1 ← field.gf320.Gf320.mul result square1
    ok (cont (iter1, square1, result1))

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::invert]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf320.Gf320.invert_loop
  (iter : core.ops.range.Range Std.Usize) (square : field.gf320.Gf320)
  (result : field.gf320.Gf320) :
  Result field.gf320.Gf320
  := do
  loop
    (fun (iter1, square1, result1) => field.gf320.Gf320.invert_loop.body iter1
      square1 result1)
    (iter, square, result)

/-- [rotatable_vrf::field::gf320::{rotatable_vrf::field::gf320::Gf320}::invert]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf320.rs' -/
@[reducible]
def _root_.rotatable_vrf.field.gf320.Gf320.invert
  (self : field.gf320.Gf320) : Result field.gf320.Gf320 := do
  field.gf320.Gf320.invert_loop
    { start := 1#usize, «end» := field.gf320.Gf320.BITS } self
    (Array.make 5#usize [ 1#u64, 0#u64, 0#u64, 0#u64, 0#u64 ])

end rotatable_vrf
