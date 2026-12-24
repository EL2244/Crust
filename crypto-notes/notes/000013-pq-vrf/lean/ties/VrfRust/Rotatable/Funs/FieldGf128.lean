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

/-- [rotatable_vrf::field::gf128::{rotatable_vrf::arch::poly::Gf128}::select]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
def _root_.rotatable_vrf.field.gf128.Gf128.select
  (self : arch.poly.Gf128) (bit : bits.Bit) : Result arch.poly.Gf128 := do
  let i ← bits.Bit.mask bit
  let mask ← lift (UScalar.cast .U128 i)
  let i1 ← arch.poly.Gf128.bits self
  let i2 ← mask <<< 64#i32
  let i3 ← lift (i2 ||| mask)
  let i4 ← lift (i1 &&& i3)
  arch.poly.Gf128.new i4

/-- [rotatable_vrf::field::gf128::{rotatable_vrf::arch::poly::Gf128}::one]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
def _root_.rotatable_vrf.field.gf128.Gf128.one : Result arch.poly.Gf128 := do
  arch.poly.Gf128.new 1#u128

/-- [rotatable_vrf::field::gf128::{rotatable_vrf::arch::poly::Gf128}::from_bit]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
def _root_.rotatable_vrf.field.gf128.Gf128.from_bit (bit : bits.Bit) : Result arch.poly.Gf128 := do
  let g ← field.gf128.Gf128.one
  field.gf128.Gf128.select g bit

/-- [rotatable_vrf::field::gf128::{rotatable_vrf::arch::poly::Gf128}::zero]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
def _root_.rotatable_vrf.field.gf128.Gf128.zero : Result arch.poly.Gf128 := do
  arch.poly.Gf128.new 0#u128

/-- [rotatable_vrf::field::gf128::{rotatable_vrf::arch::poly::Gf128}::invert]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf128.Gf128.invert_loop.body
  (iter : core.ops.range.Range Std.Usize) (square : arch.poly.Gf128)
  (result : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128 ×
    arch.poly.Gf128) arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done result)
  | some _ =>
    let square1 ← arch.poly.Gf128.mul square square
    let result1 ← arch.poly.Gf128.mul result square1
    ok (cont (iter1, square1, result1))

/-- [rotatable_vrf::field::gf128::{rotatable_vrf::arch::poly::Gf128}::invert]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf128.Gf128.invert_loop
  (iter : core.ops.range.Range Std.Usize) (square : arch.poly.Gf128)
  (result : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, square1, result1) => field.gf128.Gf128.invert_loop.body iter1
      square1 result1)
    (iter, square, result)

/-- [rotatable_vrf::field::gf128::{rotatable_vrf::arch::poly::Gf128}::invert]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
def _root_.rotatable_vrf.field.gf128.Gf128.invert
  (self : arch.poly.Gf128) : Result arch.poly.Gf128 := do
  let result ← field.gf128.Gf128.one
  field.gf128.Gf128.invert_loop { start := 1#usize, «end» := 128#usize } self
    result

/-- [rotatable_vrf::field::gf128::{rotatable_vrf::arch::poly::Gf128}::is_zero]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
def _root_.rotatable_vrf.field.gf128.Gf128.is_zero (self : arch.poly.Gf128) : Result Bool := do
  let i ← arch.poly.Gf128.bits self
  ok (i = 0#u128)

/-- [rotatable_vrf::field::gf128::dot]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.field.gf128.dot_loop.body
  (a : Slice arch.poly.Gf128) (b : Slice arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (sum : arch.poly.Unreduced) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Unreduced)
    arch.poly.Unreduced)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let g ← Slice.index_usize a i
    let g1 ← Slice.index_usize b i
    let sum1 ← arch.poly.Unreduced.add_product sum g g1
    ok (cont (iter1, sum1))

/-- [rotatable_vrf::field::gf128::dot]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.field.gf128.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice arch.poly.Gf128)
  (b : Slice arch.poly.Gf128) (sum : arch.poly.Unreduced) :
  Result arch.poly.Unreduced
  := do
  loop
    (fun (iter1, sum1) => field.gf128.dot_loop.body a b iter1 sum1)
    (iter, sum)

/-- [rotatable_vrf::field::gf128::dot]:
    Source: 'designs/d-sys-transparency/rust/src/field/gf128.rs' -/
def _root_.rotatable_vrf.field.gf128.dot
  (a : Slice arch.poly.Gf128) (b : Slice arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  let i := Slice.len a
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      arch.poly.Gf128) b { «end» := i }
  let sum ← arch.poly.Unreduced.zero
  let i1 := Slice.len a
  let sum1 ← field.gf128.dot_loop { start := 0#usize, «end» := i1 } a b1 sum
  arch.poly.Unreduced.reduce sum1

end rotatable_vrf
