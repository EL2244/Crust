-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.VoleGadgetMod
import VrfRust.Rotatable.Funs.VoleParams
import VrfRust.Rotatable.Funs.VoleProof
import VrfRust.Rotatable.Funs.VoleTree
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask_tag]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_tag_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (offset : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tag : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tag)
  | some j =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i
    let s := alloc.vec.Vec.deref v1
    let i1 ← offset + j
    let bit ← bits.Bit.of s i1
    let g ← vole.gadget.residue_weight i j
    let g1 ← field.gf128.Gf128.select g bit
    let tag1 ← arch.poly.Gf128.add tag g1
    ok (cont (iter1, tag1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask_tag]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_tag_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (offset : Std.Usize)
  (tag : arch.poly.Gf128) (i : Std.Usize) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, tag1) => vole.expansion.Expansion.mask_tag_loop0_loop0.body v
      offset i iter1 tag1)
    (iter, tag)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask_tag]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_tag_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (offset : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tag : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tag)
  | some i =>
    let tag1 ←
      vole.expansion.Expansion.mask_tag_loop0_loop0
        { start := 0#usize, «end» := vole.params.GROUP_BITS } v offset tag i
    ok (cont (iter1, tag1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask_tag]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_tag_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (offset : Std.Usize)
  (tag : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, tag1) => vole.expansion.Expansion.mask_tag_loop0.body v offset
      iter1 tag1)
    (iter, tag)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask_tag]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_tag_loop1.body
  (shares : Slice (alloc.vec.Vec Std.U64)) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tag : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tag)
  | some product =>
    let v ← Slice.index_usize shares product
    let s := alloc.vec.Vec.deref v
    let bit ← bits.Bit.of s index
    let g ← vole.gadget.product_weight product
    let g1 ← field.gf128.Gf128.select g bit
    let tag1 ← arch.poly.Gf128.add tag g1
    ok (cont (iter1, tag1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask_tag]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_tag_loop1
  (iter : core.ops.range.Range Std.Usize)
  (shares : Slice (alloc.vec.Vec Std.U64)) (index : Std.Usize)
  (tag : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, tag1) => vole.expansion.Expansion.mask_tag_loop1.body shares
      index iter1 tag1)
    (iter, tag)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask_tag]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_tag
  (self : vole.expansion.Expansion) (shares : Slice (alloc.vec.Vec Std.U64))
  (index : Std.Usize) :
  Result arch.poly.Gf128
  := do
  let offset ← vole.proof.Shape.tape_offset self.shape index
  let tag ← field.gf128.Gf128.zero
  let tag1 ←
    vole.expansion.Expansion.mask_tag_loop0
      { start := 0#usize, «end» := vole.params.DELTA_BITS } self.rows offset
      tag
  vole.expansion.Expansion.mask_tag_loop1
    { start := 0#usize, «end» := vole.gadget.PRODUCTS } shares index tag1

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::witness_tag]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.witness_tag_loop.body
  (self : vole.expansion.Expansion) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tag : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tag)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) self.rows i
    let s := alloc.vec.Vec.deref v
    let bit ← bits.Bit.of s index
    let g ← vole.gadget.lift_column i
    let g1 ← field.gf128.Gf128.select g bit
    let tag1 ← arch.poly.Gf128.add tag g1
    ok (cont (iter1, tag1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::witness_tag]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.witness_tag_loop
  (iter : core.ops.range.Range Std.Usize) (self : vole.expansion.Expansion)
  (index : Std.Usize) (tag : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, tag1) => vole.expansion.Expansion.witness_tag_loop.body self
      index iter1 tag1)
    (iter, tag)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::witness_tag]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.witness_tag
  (self : vole.expansion.Expansion) (index : Std.Usize) :
  Result arch.poly.Gf128
  := do
  let tag ← field.gf128.Gf128.zero
  vole.expansion.Expansion.witness_tag_loop
    { start := 0#usize, «end» := vole.params.DELTA_BITS } self index tag

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::tags]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.tags_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some i2 =>
    let g ←
      vole.expansion.Expansion.witness_tag
        {
          shape := { witness_bits := i, pads := i1 },
          commitments := v,
          totals := v1,
          rows := v2
        } i2
    let tags1 ← alloc.vec.Vec.push tags g
    ok (cont (iter1, tags1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::tags]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.tags_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (tags : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, tags1) => vole.expansion.Expansion.tags_loop0.body i i1 v v1
      v2 iter1 tags1)
    (iter, tags)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::tags]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.tags_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (shares : Slice (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some index =>
    let g ←
      vole.expansion.Expansion.mask_tag
        {
          shape := { witness_bits := i, pads := i1 },
          commitments := v,
          totals := v1,
          rows := v2
        } shares index
    let tags1 ← alloc.vec.Vec.push tags g
    ok (cont (iter1, tags1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::tags]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.tags_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (shares : Slice (alloc.vec.Vec Std.U64))
  (tags : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, tags1) => vole.expansion.Expansion.tags_loop1.body i i1 v v1
      v2 shares iter1 tags1)
    (iter, tags)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::tags]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.tags
  (self : vole.expansion.Expansion) (shares : Slice (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let tags ←
    vole.expansion.Expansion.tags_loop0
      { start := 0#usize, «end» := self.shape.witness_bits }
      self.shape.witness_bits self.shape.pads self.commitments self.totals
      self.rows (alloc.vec.Vec.new arch.poly.Gf128)
  let i ← vole.proof.Shape.masks self.shape
  vole.expansion.Expansion.tags_loop1 { start := 0#usize, «end» := i }
    self.shape.witness_bits self.shape.pads self.commitments self.totals
    self.rows shares tags

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::label]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.label_loop.body
  (self : vole.expansion.Expansion) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (form : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let b ← bits.Bit.of_number form i
    let b1 ← bits.Bit.is_set b
    if b1
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) v i
      let i1 ← bits.words self.shape.witness_bits
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U64) v1 { «end» := i1 }
      let s2 ← bits.add s s1
      let sum1 := deref_mut_back s2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::label]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.label_loop
  (self : vole.expansion.Expansion) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (form : Std.U128)
  (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => vole.expansion.Expansion.label_loop.body self v form
      iter1 sum1)
    (iter, sum)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::label]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.label
  (self : vole.expansion.Expansion) (form : Std.U128) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let sum ← bits.zeros self.shape.witness_bits
  let sum1 ←
    vole.expansion.Expansion.label_loop self
      { start := 0#usize, «end» := vole.params.DELTA_BITS } self.rows form sum
  let s := alloc.vec.Vec.deref sum1
  bits.cut s self.shape.witness_bits

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (offset : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (mask : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some i =>
    let i1 ← i / vole.params.GROUP_BITS
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i1
    let s := alloc.vec.Vec.deref v1
    let i2 ← i % vole.params.GROUP_BITS
    let i3 ← offset + i2
    let bit ← bits.Bit.of s i3
    let g ← vole.gadget.lift_column i
    let g1 ← field.gf128.Gf128.select g bit
    let mask1 ← arch.poly.Gf128.add mask g1
    ok (cont (iter1, mask1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.mask_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (offset : Std.Usize)
  (mask : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, mask1) => vole.expansion.Expansion.mask_loop.body v offset
      iter1 mask1)
    (iter, mask)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::mask]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.mask
  (self : vole.expansion.Expansion) (index : Std.Usize) (coins : Std.U128) :
  Result arch.poly.Gf128
  := do
  let offset ← vole.proof.Shape.tape_offset self.shape index
  let mask ← vole.gadget.spare coins
  vole.expansion.Expansion.mask_loop
    { start := 0#usize, «end» := vole.params.DELTA_BITS } self.totals offset
    mask

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::corrections]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.corrections_loop.body
  (self : vole.expansion.Expansion) (witness : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (corrections : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done corrections)
  | some group =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) self.totals group
    let s := alloc.vec.Vec.deref v
    let correction ← bits.cut s self.shape.witness_bits
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut correction)
    let s2 ← bits.add s1 witness
    let correction1 := deref_mut_back s2
    let corrections1 ← alloc.vec.Vec.push corrections correction1
    ok (cont (iter1, corrections1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::corrections]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.corrections_loop
  (iter : core.ops.range.Range Std.Usize) (self : vole.expansion.Expansion)
  (witness : Slice Std.U64)
  (corrections : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, corrections1) =>
      vole.expansion.Expansion.corrections_loop.body self witness iter1
      corrections1)
    (iter, corrections)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::corrections]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.corrections
  (self : vole.expansion.Expansion) (witness : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let corrections :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) vole.params.GROUPS
  vole.expansion.Expansion.corrections_loop
    { start := 0#usize, «end» := vole.params.GROUPS } self witness corrections

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::add_group]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.add_group_loop0_loop0.body
  (tapes : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U64)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ((alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, sums))
  | some i =>
    let i1 ← 2#usize * i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) tapes i1
    let sum ← alloc.vec.CloneVec.clone core.clone.CloneU64 v
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) tapes i3
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← bits.add s s1
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut row)
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) tapes i5
    let s4 := alloc.vec.Vec.deref v2
    let s5 ← bits.add s3 s4
    let sum1 := deref_mut_back s2
    let sums1 ← alloc.vec.Vec.push sums sum1
    let row1 := deref_mut_back1 s5
    ok (cont (iter1, row1, sums1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::add_group]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.add_group_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tapes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (row : alloc.vec.Vec Std.U64)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, row1, sums1) =>
      vole.expansion.Expansion.add_group_loop0_loop0.body tapes iter1 row1
      sums1)
    (iter, row, sums)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::add_group]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.add_group_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : vole.expansion.Expansion)
  (tapes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vole.expansion.Expansion × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    (vole.expansion.Expansion × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, tapes))
  | some _ =>
    let i ← vole.proof.Shape.tape_bits self.shape
    let row ← bits.zeros i
    let i1 := alloc.vec.Vec.len tapes
    let i2 ← i1 / 2#usize
    let sums := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) i2
    let i3 := alloc.vec.Vec.len tapes
    let i4 ← i3 / 2#usize
    let (row1, sums1) ←
      vole.expansion.Expansion.add_group_loop0_loop0
        { start := 0#usize, «end» := i4 } tapes row sums
    let v ← alloc.vec.Vec.push self.rows row1
    ok (cont (iter1, { self with rows := v }, sums1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::add_group]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.add_group_loop0
  (iter : core.ops.range.Range Std.Usize) (self : vole.expansion.Expansion)
  (tapes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (vole.expansion.Expansion × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, self1, tapes1) =>
      vole.expansion.Expansion.add_group_loop0.body iter1 self1 tapes1)
    (iter, self, tapes)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::add_group]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.add_group
  (self : vole.expansion.Expansion)
  (tapes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result vole.expansion.Expansion
  := do
  let (self1, tapes1) ←
    vole.expansion.Expansion.add_group_loop0
      { start := 0#usize, «end» := vole.params.GROUP_BITS } self tapes
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U64)) tapes1 0#usize
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v
  let v2 ← alloc.vec.Vec.push self1.totals v1
  ok { self1 with totals := v2 }

/-- [rotatable_vrf::vole::expansion::expand]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.expand
  (salt : Std.U128) (tree : Slice (Option Std.U128)) (node : Std.Usize)
  (len : Std.Usize) :
  Result ((Array Std.U8 32#usize) × (alloc.vec.Vec Std.U64))
  := do
  let known ← Slice.index_usize tree node
  match known with
  | none =>
    let a := Array.repeat 32#usize 0#u8
    let v ← bits.zeros len
    ok (a, v)
  | some seed => let i ← bits.words len
                 hash.leaf salt node seed i

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::tapes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.tapes_loop.body
  (salt : Std.U128) (tree : Slice (Option Std.U128)) (group : Std.Usize)
  (origin : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (tapes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, tapes))
  | some position =>
    let index ← lift (position ^^^ origin)
    let i ← vole.tree.leaf_node group index
    let (commitment, tape) ← vole.expansion.expand salt tree i len
    let i1 ← group * vole.params.GROUP_SIZE
    let i2 ← i1 + index
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i2
    let tapes1 ← alloc.vec.Vec.push tapes tape
    let v1 := index_mut_back commitment
    ok (cont (iter1, v1, tapes1))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::tapes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.tapes_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (salt : Std.U128)
  (tree : Slice (Option Std.U128)) (group : Std.Usize) (origin : Std.Usize)
  (len : Std.Usize) (tapes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, v1, tapes1) => vole.expansion.Expansion.tapes_loop.body salt
      tree group origin len iter1 v1 tapes1)
    (iter, v, tapes)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::tapes]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.tapes
  (self : vole.expansion.Expansion) (salt : Std.U128)
  (tree : Slice (Option Std.U128)) (group : Std.Usize) (origin : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × vole.expansion.Expansion)
  := do
  let len ← vole.proof.Shape.tape_bits self.shape
  let tapes :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) vole.params.GROUP_SIZE
  let (v, tapes1) ←
    vole.expansion.Expansion.tapes_loop
      { start := 0#usize, «end» := vole.params.GROUP_SIZE } self.commitments
      salt tree group origin len tapes
  ok (tapes1, { self with commitments := v })

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::new]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.new_loop.body
  (salt : Std.U128) (tree : Slice (Option Std.U128)) (origin : Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (expansion : vole.expansion.Expansion) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vole.expansion.Expansion) vole.expansion.Expansion)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expansion)
  | some group =>
    let i ← vole.tree.hidden_index origin group
    let (tapes, expansion1) ←
      vole.expansion.Expansion.tapes expansion salt tree group i
    let expansion2 ← vole.expansion.Expansion.add_group expansion1 tapes
    ok (cont (iter1, expansion2))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::new]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.new_loop
  (iter : core.ops.range.Range Std.Usize) (salt : Std.U128)
  (tree : Slice (Option Std.U128)) (origin : Std.U128)
  (expansion : vole.expansion.Expansion) :
  Result vole.expansion.Expansion
  := do
  loop
    (fun (iter1, expansion1) => vole.expansion.Expansion.new_loop.body salt
      tree origin iter1 expansion1)
    (iter, expansion)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::new]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.new
  (shape : vole.proof.Shape) (salt : Std.U128) (tree : Slice (Option Std.U128))
  (origin : Std.U128) :
  Result vole.expansion.Expansion
  := do
  let a := Array.repeat 32#usize 0#u8
  let i ← vole.params.GROUPS * vole.params.GROUP_SIZE
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a i
  let v1 :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) vole.params.GROUPS
  let v2 :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) vole.params.DELTA_BITS
  vole.expansion.Expansion.new_loop
    { start := 0#usize, «end» := vole.params.GROUPS } salt tree origin
    { shape, commitments := v, totals := v1, rows := v2 }

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::correct]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.correct_loop0.body
  (challenge : Std.U128) (hidden : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (self : vole.expansion.Expansion) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vole.expansion.Expansion) vole.expansion.Expansion)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some group =>
    let index ← vole.tree.hidden_index challenge group
    let a ← Slice.index_usize hidden group
    let i ← group * vole.params.GROUP_SIZE
    let i1 ← i + index
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) self.commitments i1
    let v := index_mut_back a
    ok (cont (iter1, { self with commitments := v }))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::correct]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.correct_loop0
  (iter : core.ops.range.Range Std.Usize) (self : vole.expansion.Expansion)
  (challenge : Std.U128) (hidden : Slice (Array Std.U8 32#usize)) :
  Result vole.expansion.Expansion
  := do
  loop
    (fun (iter1, self1) => vole.expansion.Expansion.correct_loop0.body
      challenge hidden iter1 self1)
    (iter, self)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::correct]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.vole.expansion.Expansion.correct_loop1.body
  (challenge : Std.U128) (corrections : Slice (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (self : vole.expansion.Expansion) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    vole.expansion.Expansion) vole.expansion.Expansion)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let b ← bits.Bit.of_number challenge i
    let b1 ← bits.Bit.is_set b
    if b1
    then
      let (v, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) self.rows i
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
      let i1 ← i / vole.params.GROUP_BITS
      let v1 ← Slice.index_usize corrections i1
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← bits.add s s1
      let v2 := deref_mut_back s2
      let v3 := index_mut_back v2
      ok (cont (iter1, { self with rows := v3 }))
    else ok (cont (iter1, self))

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::correct]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.vole.expansion.Expansion.correct_loop1
  (iter : core.ops.range.Range Std.Usize) (self : vole.expansion.Expansion)
  (challenge : Std.U128) (corrections : Slice (alloc.vec.Vec Std.U64)) :
  Result vole.expansion.Expansion
  := do
  loop
    (fun (iter1, self1) => vole.expansion.Expansion.correct_loop1.body
      challenge corrections iter1 self1)
    (iter, self)

/-- [rotatable_vrf::vole::expansion::{rotatable_vrf::vole::expansion::Expansion}::correct]:
    Source: 'designs/d-sys-transparency/rust/src/vole/expansion.rs' -/
def _root_.rotatable_vrf.vole.expansion.Expansion.correct
  (self : vole.expansion.Expansion) (challenge : Std.U128)
  (hidden : Slice (Array Std.U8 32#usize))
  (corrections : Slice (alloc.vec.Vec Std.U64)) :
  Result vole.expansion.Expansion
  := do
  let self1 ←
    vole.expansion.Expansion.correct_loop0
      { start := 0#usize, «end» := vole.params.GROUPS } self challenge hidden
  vole.expansion.Expansion.correct_loop1
    { start := 0#usize, «end» := vole.params.DELTA_BITS } self1 challenge
    corrections

end rotatable_vrf
