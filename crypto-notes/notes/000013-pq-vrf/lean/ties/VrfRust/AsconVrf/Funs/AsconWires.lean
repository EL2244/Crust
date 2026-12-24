-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.PrimitivesField
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::ascon::wires::{ascon_vrf::ascon::wires::Wires}::load]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.wires.Wires.load_loop.body
  (point : Slice primitives.field.Gf128) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some j =>
    let i ← «at» + j
    let g ← Slice.index_usize point i
    let a ← Array.update wires j g
    ok (cont (iter1, a))

/-- [ascon_vrf::ascon::wires::{ascon_vrf::ascon::wires::Wires}::load]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.wires.Wires.load_loop
  (iter : core.ops.range.Range Std.Usize)
  (point : Slice primitives.field.Gf128) («at» : Std.Usize)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, wires1) => ascon.wires.Wires.load_loop.body point «at» iter1
      wires1)
    (iter, wires)

/-- [ascon_vrf::ascon::wires::{ascon_vrf::ascon::wires::Wires}::load]:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
def _root_.ascon_vrf.ascon.wires.Wires.load
  (point : Slice primitives.field.Gf128) («at» : Std.Usize) (len : Std.Usize) :
  Result ascon.wires.Wires
  := do
  let g ← primitives.field.Gf128.ZERO
  let wires := Array.repeat 64#usize g
  let wires1 ←
    ascon.wires.Wires.load_loop { start := 0#usize, «end» := len } point «at»
      wires
  ok wires1

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::from_bits]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.from_bits_loop.body
  (bits : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some j =>
    let i ← bits >>> j
    let i1 ← lift (i &&& 1#u64)
    let i2 ← lift (UScalar.cast .U128 i1)
    let g ← primitives.field.Gf128.new i2
    let a ← Array.update wires j g
    ok (cont (iter1, a))

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::from_bits]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.from_bits_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U64)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, wires1) =>
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.from_bits_loop.body bits
      iter1 wires1)
    (iter, wires)

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::from_bits]:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.from_bits
  (bits : Std.U64) : Result ascon.wires.Wires := do
  let g ← primitives.field.Gf128.ZERO
  let wires := Array.repeat 64#usize g
  let wires1 ←
    ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.from_bits_loop
      { start := 0#usize, «end» := 64#usize } bits wires
  ok wires1

/-- [ascon_vrf::ascon::wires::{impl core::clone::Clone for ascon_vrf::ascon::wires::Wires}::clone]:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
def _root_.ascon_vrf.ascon.wires.Wires.Insts.CoreCloneClone.clone
  (self : ascon.wires.Wires) : Result ascon.wires.Wires := do
  ok self

/-- Trait implementation: [ascon_vrf::ascon::wires::{impl core::clone::Clone for ascon_vrf::ascon::wires::Wires}]
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.CoreCloneClone : core.clone.Clone ascon.wires.Wires
  := {
  clone := ascon.wires.Wires.Insts.CoreCloneClone.clone
}

/-- [ascon_vrf::ascon::wires::{ascon_vrf::ascon::wires::Wires}::add_selected]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.wires.Wires.add_selected_loop.body
  (self : ascon.wires.Wires) (other : ascon.wires.Wires) (bits : Std.U64) :
  Result (ControlFlow (ascon.wires.Wires × ascon.wires.Wires × Std.U64)
    ascon.wires.Wires)
  := do
  if bits != 0#u64
  then
    let i ← core.num.U64.trailing_zeros bits
    let j ← lift (UScalar.cast .Usize i)
    let (g, index_mut_back) ← Array.index_mut_usize self j
    let g1 ← Array.index_usize other j
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g1
    let i1 ← bits - 1#u64
    let bits1 ← lift (bits &&& i1)
    let a := index_mut_back g2
    ok (cont (a, other, bits1))
  else ok (done self)

/-- [ascon_vrf::ascon::wires::{ascon_vrf::ascon::wires::Wires}::add_selected]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.wires.Wires.add_selected_loop
  (self : ascon.wires.Wires) (other : ascon.wires.Wires) (bits : Std.U64) :
  Result ascon.wires.Wires
  := do
  loop
    (fun (self1, other1, bits1) => ascon.wires.Wires.add_selected_loop.body
      self1 other1 bits1)
    (self, other, bits)

/-- [ascon_vrf::ascon::wires::{ascon_vrf::ascon::wires::Wires}::add_selected]:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.wires.Wires.add_selected
  (self : ascon.wires.Wires) (other : ascon.wires.Wires) (bits : Std.U64) :
  Result ascon.wires.Wires
  := do
  ascon.wires.Wires.add_selected_loop self other bits

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::add_rotations]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.add_rotations_loop.body
  (a : Std.Usize) (b : Std.Usize)
  (twice : Array primitives.field.Gf128 128#usize)
  (iter : core.ops.range.Range Std.Usize)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some j =>
    let (g, index_mut_back) ← Array.index_mut_usize wires j
    let i ← a + j
    let g1 ← Array.index_usize twice i
    let i1 ← b + j
    let g2 ← Array.index_usize twice i1
    let g3 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g1 g2
    let g4 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g3
    let a1 := index_mut_back g4
    ok (cont (iter1, a1))

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::add_rotations]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.add_rotations_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Std.Usize)
  (twice : Array primitives.field.Gf128 128#usize)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, wires1) =>
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.add_rotations_loop.body a
      b twice iter1 wires1)
    (iter, wires)

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::add_rotations]:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.add_rotations
  (self : ascon.wires.Wires) (a : Std.U32) (b : Std.U32) :
  Result ascon.wires.Wires
  := do
  let i ← lift (UScalar.cast .Usize a)
  let a1 ← i % 64#usize
  let i1 ← lift (UScalar.cast .Usize b)
  let b1 ← i1 % 64#usize
  let g ← primitives.field.Gf128.ZERO
  let twice := Array.repeat 128#usize g
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice primitives.field.Gf128))
      twice { «end» := 64#usize }
  let s1 ← lift (Array.to_slice self)
  let s2 ←
    core.slice.Slice.copy_from_slice
      primitives.field.Gf128.Insts.CoreMarkerCopy s s1
  let twice1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice primitives.field.Gf128))
      twice1 { start := 64#usize }
  let s4 ← lift (Array.to_slice self)
  let s5 ←
    core.slice.Slice.copy_from_slice
      primitives.field.Gf128.Insts.CoreMarkerCopy s3 s4
  let twice2 := index_mut_back1 s5
  let wires ←
    ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.add_rotations_loop
      { start := 0#usize, «end» := 64#usize } a1 b1 twice2 self
  ok wires

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::not]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.not_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some j =>
    let (g, index_mut_back) ← Array.index_mut_usize wires j
    let g1 ← primitives.field.Gf128.ONE
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g1
    let a := index_mut_back g2
    ok (cont (iter1, a))

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::not]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.not_loop
  (iter : core.ops.range.Range Std.Usize)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, wires1) =>
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.not_loop.body iter1
      wires1)
    (iter, wires)

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::not]:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.not
  (self : ascon.wires.Wires) : Result ascon.wires.Wires := do
  let wires ←
    ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.not_loop
      { start := 0#usize, «end» := 64#usize } self
  ok wires

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::and]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.and_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : ascon.wires.Wires)
  (other : ascon.wires.Wires) (wires : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ascon.wires.Wires ×
    ascon.wires.Wires × (Array primitives.field.Gf128 64#usize)) (Array
    primitives.field.Gf128 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some j =>
    let g ← Array.index_usize self j
    let g1 ← Array.index_usize other j
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g g1
    let a ← Array.update wires j g2
    ok (cont (iter1, self, other, a))

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::and]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.and_loop
  (iter : core.ops.range.Range Std.Usize) (self : ascon.wires.Wires)
  (other : ascon.wires.Wires) (wires : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, self1, other1, wires1) =>
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.and_loop.body iter1 self1
      other1 wires1)
    (iter, self, other, wires)

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::and]:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.and
  (self : ascon.wires.Wires) (other : ascon.wires.Wires) :
  Result ascon.wires.Wires
  := do
  let g ← primitives.field.Gf128.ZERO
  let wires := Array.repeat 64#usize g
  let wires1 ←
    ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.and_loop
      { start := 0#usize, «end» := 64#usize } self other wires
  ok wires1

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::xor]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.xor_loop.body
  (iter : core.ops.range.Range Std.Usize) (other : ascon.wires.Wires)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ascon.wires.Wires ×
    (Array primitives.field.Gf128 64#usize)) (Array primitives.field.Gf128
    64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some j =>
    let (g, index_mut_back) ← Array.index_mut_usize wires j
    let g1 ← Array.index_usize other j
    let g2 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign g g1
    let a := index_mut_back g2
    ok (cont (iter1, other, a))

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::xor]: loop 0:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[rust_loop]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.xor_loop
  (iter : core.ops.range.Range Std.Usize) (other : ascon.wires.Wires)
  (wires : Array primitives.field.Gf128 64#usize) :
  Result (Array primitives.field.Gf128 64#usize)
  := do
  loop
    (fun (iter1, other1, wires1) =>
      ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.xor_loop.body iter1
      other1 wires1)
    (iter, other, wires)

/-- [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}::xor]:
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.xor
  (self : ascon.wires.Wires) (other : ascon.wires.Wires) :
  Result ascon.wires.Wires
  := do
  let wires ←
    ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.xor_loop
      { start := 0#usize, «end» := 64#usize } other self
  ok wires

/-- Trait implementation: [ascon_vrf::ascon::wires::{impl core::marker::Copy for ascon_vrf::ascon::wires::Wires}]
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.CoreMarkerCopy : core.marker.Copy ascon.wires.Wires
  := {
  cloneInst := ascon.wires.Wires.Insts.CoreCloneClone
}

/-- Trait implementation: [ascon_vrf::ascon::wires::{impl vrf_primitives::ascon::Lane for ascon_vrf::ascon::wires::Wires}]
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.wires.Wires.Insts.Vrf_primitivesAsconLane : vrf_primitives.ascon.Lane
  ascon.wires.Wires := {
  coremarkerCopyInst := ascon.wires.Wires.Insts.CoreMarkerCopy
  from_bits := ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.from_bits
  xor := ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.xor
  and := ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.and
  not := ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.not
  add_rotations :=
    ascon.wires.Wires.Insts.Vrf_primitivesAsconLane.add_rotations
}

end ascon_vrf
