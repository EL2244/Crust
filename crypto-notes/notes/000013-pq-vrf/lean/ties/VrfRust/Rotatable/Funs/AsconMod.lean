-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.FieldGf320
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::KeySize}::input_lanes]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.KeySize.input_lanes
  (self : ascon.KeySize) : Result (Array Std.Usize 3#usize) := do
  match self with
  | ascon.KeySize.Bits128 =>
    ok (Array.make 3#usize [ 1#usize, 2#usize, 0#usize ])
  | ascon.KeySize.Bits136 =>
    ok (Array.make 3#usize [ 0#usize, 4#usize, 2#usize ])

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::KeySize}::bits]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.KeySize.bits (self : ascon.KeySize) : Result Std.Usize := do
  match self with
  | ascon.KeySize.Bits128 => ok 128#usize
  | ascon.KeySize.Bits136 => ok 136#usize

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::input_mask]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.Key.input_mask_loop.body
  (a : Array Std.U64 3#usize) (lanes : Array Std.Usize 3#usize)
  (iter : core.ops.range.Range Std.Usize) (mask : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize lanes i
    let a1 ← Array.update mask i2 i1
    ok (cont (iter1, a1))

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::input_mask]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.Key.input_mask_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 3#usize)
  (lanes : Array Std.Usize 3#usize) (mask : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, mask1) => ascon.Key.input_mask_loop.body a lanes iter1 mask1)
    (iter, mask)

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::input_mask]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.Key.input_mask (self : ascon.Key) : Result field.gf320.Gf320 := do
  let lanes ← ascon.KeySize.input_lanes self.size
  let mask := Array.repeat 5#usize 0#u64
  let mask1 ←
    ascon.Key.input_mask_loop { start := 0#usize, «end» := 3#usize } 
      self.words lanes mask
  ok mask1

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::rounds]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.Key.rounds
  (self : ascon.Key) (input : field.gf320.Gf320) (count : Std.Usize) :
  Result field.gf320.Gf320
  := do
  let g ← ascon.Key.input_mask self
  let g1 ← field.gf320.Gf320.add input g
  let s ←
    vrf_primitives.ascon.State.forwards vrf_primitives.U64.Insts.Vrf_primitivesAsconLane g1
      0#usize count
  ok s

/-- [rotatable_vrf::ascon::{impl core::clone::Clone for rotatable_vrf::ascon::KeySize}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.KeySize.Insts.CoreCloneClone.clone
  (self : ascon.KeySize) : Result ascon.KeySize := do
  ok self

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::from_bytes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.ascon.Key.from_bytes_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize)) (Array Std.U64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← Slice.index_usize bytes i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let i7 ← Array.index_usize words i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update words i6 i8
    ok (cont (iter1, a))

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::from_bytes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.ascon.Key.from_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (words : Array Std.U64 3#usize) :
  Result (Array Std.U64 3#usize)
  := do
  loop
    (fun (iter1, words1) => ascon.Key.from_bytes_loop.body bytes iter1 words1)
    (iter, words)

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::from_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.Key.from_bytes
  (size : ascon.KeySize) (bytes : Slice Std.U8) :
  Result (core.result.Result ascon.Key error.Error)
  := do
  let i := Slice.len bytes
  let i1 ← ascon.KeySize.bits size
  let i2 ← i1 / 8#usize
  if i != i2
  then ok (core.result.Result.Err error.Error.BadLength)
  else
    let words := Array.repeat 3#usize 0#u64
    let i3 := Slice.len bytes
    let words1 ←
      ascon.Key.from_bytes_loop { start := 0#usize, «end» := i3 } bytes words
    ok (core.result.Result.Ok { size, words := words1 })

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::output_mask]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.Key.output_mask (self : ascon.Key) : Result field.gf320.Gf320 := do
  let i ← Array.index_usize self.words 0#usize
  let i1 ← Array.index_usize self.words 1#usize
  let mask ←
    vrf_primitives.ascon.State.linear vrf_primitives.U64.Insts.Vrf_primitivesAsconLane
      (Array.make 5#usize [ 0#u64, 0#u64, 0#u64, i, i1 ])
  ok mask

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::encrypt]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.Key.encrypt
  (self : ascon.Key) (input : field.gf320.Gf320) :
  Result field.gf320.Gf320
  := do
  let g ← ascon.Key.rounds self input vrf_primitives.ascon.ROUNDS
  let g1 ← ascon.Key.output_mask self
  field.gf320.Gf320.add g g1

/-- [rotatable_vrf::ascon::{rotatable_vrf::ascon::Key}::decrypt]:
    Source: 'designs/d-sys-transparency/rust/src/ascon/mod.rs' -/
def _root_.rotatable_vrf.ascon.Key.decrypt
  (self : ascon.Key) (output : field.gf320.Gf320) :
  Result field.gf320.Gf320
  := do
  let g ← ascon.Key.output_mask self
  let g1 ← field.gf320.Gf320.add output g
  let s ←
    vrf_primitives.ascon.State.backwards vrf_primitives.U64.Insts.Vrf_primitivesAsconLane g1
      0#usize vrf_primitives.ascon.ROUNDS
  let g2 ← ascon.Key.input_mask self
  field.gf320.Gf320.add s g2

end rotatable_vrf
