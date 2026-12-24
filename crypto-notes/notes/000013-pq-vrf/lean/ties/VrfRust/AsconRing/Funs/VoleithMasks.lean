-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.Params
import VrfRust.AsconRing.Funs.PrimitivesBits
import VrfRust.AsconRing.Funs.PrimitivesField
import VrfRust.AsconRing.Funs.PrimitivesSecret
import VrfRust.AsconRing.Funs.VoleithChallenge
import VrfRust.AsconRing.Funs.VoleithGadgetMod
import VrfRust.AsconRing.Funs.VoleithGadgetTables
import VrfRust.AsconRing.Funs.VoleithVole
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::voleith::masks::product_part]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.product_part_loop.body
  (products : Array Std.U64 312#usize) (mask : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let i ← Array.index_usize voleith.gadget.tables.PRODUCT_WEIGHTS e
    let i1 ← Array.index_usize products e
    let i2 ← i1 >>> mask
    let i3 ← lift (i2 &&& 1#u64)
    let g ← primitives.field.Gf128.times_bit i i3
    let sum1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign sum g
    ok (cont (iter1, sum1))

/-- [ascon_ring_vrf::voleith::masks::product_part]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.product_part_loop
  (iter : core.ops.range.Range Std.Usize) (products : Array Std.U64 312#usize)
  (mask : Std.Usize) (sum : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, sum1) => voleith.masks.product_part_loop.body products mask
      iter1 sum1)
    (iter, sum)

/-- [ascon_ring_vrf::voleith::masks::product_part]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.voleith.masks.product_part
  (products : Array Std.U64 312#usize) (mask : Std.Usize) :
  Result primitives.field.Gf128
  := do
  voleith.masks.product_part_loop
    { start := 0#usize, «end» := params.PRODUCTS } products mask
    primitives.field.Gf128.ZERO

/-- [ascon_ring_vrf::voleith::masks::residue]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.residue
  (tape : primitives.bits.Bits 22#usize) (mask : Std.Usize) :
  Result Std.U64
  := do
  let i ← mask * params.INDEX_BITS
  let i1 ← params.WITNESS_BITS
  let i2 ← i1 + i
  primitives.bits.Bits.range tape i2 params.INDEX_BITS

/-- [ascon_ring_vrf::voleith::masks::residue_share]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.residue_share_loop.body
  (sums : voleith.vole.TapeSums) (group : Std.Usize) (mask : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let v := sums.rows
    let i ← group * params.INDEX_BITS
    let i1 ← i + params.INDEX_BITS
    let i2 ← i1 - 1#usize
    let i3 ← i2 - t
    let row ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (primitives.bits.Bits 22#usize)) v i3
    let i4 ← sum <<< 1#i32
    let i5 ← voleith.masks.residue row mask
    let sum1 ← lift (i4 ^^^ i5)
    let i6 ← Array.index_usize voleith.gadget.MODULI group
    let i7 ← sum1 >>> params.INDEX_BITS
    let i8 ← primitives.secret.mask i7
    let i9 ← lift (i6 &&& i8)
    let sum2 ← lift (sum1 ^^^ i9)
    ok (cont (iter1, sum2))

/-- [ascon_ring_vrf::voleith::masks::residue_share]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.residue_share_loop
  (iter : core.ops.range.Range Std.Usize) (sums : voleith.vole.TapeSums)
  (group : Std.Usize) (mask : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => voleith.masks.residue_share_loop.body sums group mask
      iter1 sum1)
    (iter, sum)

/-- [ascon_ring_vrf::voleith::masks::residue_share]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.voleith.masks.residue_share
  (sums : voleith.vole.TapeSums) (group : Std.Usize) (mask : Std.Usize) :
  Result Std.U64
  := do
  voleith.masks.residue_share_loop
    { start := 0#usize, «end» := params.INDEX_BITS } sums group mask 0#u64

/-- [ascon_ring_vrf::voleith::masks::residue_part]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.residue_part_loop.body
  (sums : voleith.vole.TapeSums) (mask : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (shares : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some group =>
    let i ← voleith.masks.residue_share sums group mask
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← group * params.INDEX_BITS
    let i3 ← i1 <<< i2
    let shares1 ← lift (shares ||| i3)
    ok (cont (iter1, shares1))

/-- [ascon_ring_vrf::voleith::masks::residue_part]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.residue_part_loop
  (iter : core.ops.range.Range Std.Usize) (sums : voleith.vole.TapeSums)
  (mask : Std.Usize) (shares : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, shares1) => voleith.masks.residue_part_loop.body sums mask
      iter1 shares1)
    (iter, shares)

/-- [ascon_ring_vrf::voleith::masks::residue_part]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.residue_part
  (sums : voleith.vole.TapeSums) (mask : Std.Usize) :
  Result primitives.field.Gf128
  := do
  let shares ←
    voleith.masks.residue_part_loop
      { start := 0#usize, «end» := params.GROUPS } sums mask 0#u128
  let s ← lift (Array.to_slice voleith.gadget.tables.RESIDUE_WEIGHTS)
  primitives.field.Gf128.subset_sum s shares

/-- [ascon_ring_vrf::voleith::masks::combine]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.combine_loop.body
  (sums : voleith.vole.TapeSums) (products : Array Std.U64 312#usize)
  (iter : core.ops.range.Range Std.Usize)
  (combined : Array primitives.field.Gf128 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 12#usize)) (Array primitives.field.Gf128 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done combined)
  | some mask =>
    let g ← voleith.masks.residue_part sums mask
    let g1 ← voleith.masks.product_part products mask
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1
    let a ← Array.update combined mask g2
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::masks::combine]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.combine_loop
  (iter : core.ops.range.Range Std.Usize) (sums : voleith.vole.TapeSums)
  (products : Array Std.U64 312#usize)
  (combined : Array primitives.field.Gf128 12#usize) :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  loop
    (fun (iter1, combined1) => voleith.masks.combine_loop.body sums products
      iter1 combined1)
    (iter, combined)

/-- [ascon_ring_vrf::voleith::masks::combine]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.combine
  (sums : voleith.vole.TapeSums) (products : Array Std.U64 312#usize) :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  let combined := Array.repeat 12#usize primitives.field.Gf128.ZERO
  let i ← params.MASKS
  voleith.masks.combine_loop { start := 0#usize, «end» := i } sums products
    combined

/-- [ascon_ring_vrf::voleith::masks::label]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.label_loop.body
  (sums : voleith.vole.TapeSums) (form : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (sum : primitives.bits.Bits 22#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (primitives.bits.Bits
    22#usize)) (primitives.bits.Bits 22#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some row =>
    let i ← form >>> row
    let i1 ← lift (i &&& 1#u128)
    if i1 = 1#u128
    then
      let v := sums.rows
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (primitives.bits.Bits 22#usize)) v row
      let sum1 ← primitives.bits.Bits.xor_assign sum b
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [ascon_ring_vrf::voleith::masks::label]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.label_loop
  (iter : core.ops.range.Range Std.Usize) (sums : voleith.vole.TapeSums)
  (form : Std.U128) (sum : primitives.bits.Bits 22#usize) :
  Result (primitives.bits.Bits 22#usize)
  := do
  loop
    (fun (iter1, sum1) => voleith.masks.label_loop.body sums form iter1 sum1)
    (iter, sum)

/-- [ascon_ring_vrf::voleith::masks::label]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.label
  (sums : voleith.vole.TapeSums) (form : Std.U128) :
  Result (primitives.bits.Bits 19#usize)
  := do
  let sum ← primitives.bits.Bits.zero 22#usize
  let i ← params.CHALLENGE_BITS
  let sum1 ←
    voleith.masks.label_loop { start := 0#usize, «end» := i } sums form sum
  voleith.vole.witness_part sum1

/-- [ascon_ring_vrf::voleith::masks::labels]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.labels_loop.body
  (sums : voleith.vole.TapeSums) (iter : core.ops.range.Range Std.Usize)
  (labels : primitives.secret.SecretBuffer (primitives.bits.Bits 19#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (primitives.secret.SecretBuffer (primitives.bits.Bits 19#usize)))
    (primitives.secret.SecretBuffer (primitives.bits.Bits 19#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done labels)
  | some e =>
    let i ← Array.index_usize voleith.gadget.tables.CHALLENGE_FORMS e
    let b ← voleith.masks.label sums i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (primitives.bits.Bits 19#usize)) labels e
    let v := index_mut_back b
    ok (cont (iter1, v))

/-- [ascon_ring_vrf::voleith::masks::labels]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.labels_loop
  (iter : core.ops.range.Range Std.Usize) (sums : voleith.vole.TapeSums)
  (labels : primitives.secret.SecretBuffer (primitives.bits.Bits 19#usize)) :
  Result (primitives.secret.SecretBuffer (primitives.bits.Bits 19#usize))
  := do
  loop
    (fun (iter1, labels1) => voleith.masks.labels_loop.body sums iter1 labels1)
    (iter, labels)

/-- [ascon_ring_vrf::voleith::masks::labels]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.labels
  (sums : voleith.vole.TapeSums) :
  Result (primitives.secret.SecretBuffer (primitives.bits.Bits 19#usize))
  := do
  let b ← primitives.bits.Bits.zero 19#usize
  let labels ←
    primitives.secret.SecretBuffer.filled
      (primitives.bits.Bits.Insts.CoreMarkerCopy 19#usize)
      (primitives.bits.Bits.Insts.CoreDefaultDefault 19#usize) b
      params.PRODUCTS
  voleith.masks.labels_loop { start := 0#usize, «end» := params.PRODUCTS } sums
    labels

/-- [ascon_ring_vrf::voleith::masks::factors]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.factors_loop.body
  (e : Std.Usize) (slopes : Array primitives.field.Gf128 12#usize)
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some mask =>
    let i ← Array.index_usize voleith.gadget.tables.MASK_FORMS e
    let g ← Array.index_usize slopes mask
    let i1 ← primitives.bits.apply_form i g
    let i2 ← i1 <<< mask
    let bits1 ← lift (bits ||| i2)
    ok (cont (iter1, bits1))

/-- [ascon_ring_vrf::voleith::masks::factors]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.factors_loop
  (iter : core.ops.range.Range Std.Usize) (e : Std.Usize)
  (slopes : Array primitives.field.Gf128 12#usize) (bits : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, bits1) => voleith.masks.factors_loop.body e slopes iter1
      bits1)
    (iter, bits)

/-- [ascon_ring_vrf::voleith::masks::factors]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.factors
  (e : Std.Usize) (slopes : Array primitives.field.Gf128 12#usize) :
  Result Std.U64
  := do
  let i ← params.MASKS
  voleith.masks.factors_loop { start := 0#usize, «end» := i } e slopes 0#u64

/-- [ascon_ring_vrf::voleith::masks::slope]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.slope_loop.body
  (sums : voleith.vole.TapeSums) (mask : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (residues : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done residues)
  | some group =>
    let v := sums.totals
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (primitives.bits.Bits 22#usize)) v group
    let i ← voleith.masks.residue b mask
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← group * params.INDEX_BITS
    let i3 ← i1 <<< i2
    let residues1 ← lift (residues ||| i3)
    ok (cont (iter1, residues1))

/-- [ascon_ring_vrf::voleith::masks::slope]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.slope_loop
  (iter : core.ops.range.Range Std.Usize) (sums : voleith.vole.TapeSums)
  (mask : Std.Usize) (residues : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, residues1) => voleith.masks.slope_loop.body sums mask iter1
      residues1)
    (iter, residues)

/-- [ascon_ring_vrf::voleith::masks::slope]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.slope
  (sums : voleith.vole.TapeSums) (mask : Std.Usize) (coin : Std.U8) :
  Result primitives.field.Gf128
  := do
  let residues ←
    voleith.masks.slope_loop { start := 0#usize, «end» := params.GROUPS } sums
      mask 0#u128
  let i ← lift (UScalar.cast .U128 coin)
  let i1 ← params.CHALLENGE_BITS
  let i2 ← 128#usize - i1
  let i3 ← 1#u128 <<< i2
  let quotient ← i % i3
  let s ← lift (Array.to_slice voleith.gadget.tables.LIFT)
  let g ← primitives.field.Gf128.subset_sum s residues
  let g1 ←
    primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul
      voleith.gadget.MODULUS quotient
  primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g1

/-- [ascon_ring_vrf::voleith::masks::{ascon_ring_vrf::voleith::masks::Masks}::new]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.Masks.new_loop0.body
  (sums : voleith.vole.TapeSums) (coins : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (slopes : Array primitives.field.Gf128 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 12#usize)) (Array primitives.field.Gf128 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slopes)
  | some mask =>
    let i ← Slice.index_usize coins mask
    let g ← voleith.masks.slope sums mask i
    let a ← Array.update slopes mask g
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::masks::{ascon_ring_vrf::voleith::masks::Masks}::new]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.Masks.new_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : voleith.vole.TapeSums)
  (coins : Slice Std.U8) (slopes : Array primitives.field.Gf128 12#usize) :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  loop
    (fun (iter1, slopes1) => voleith.masks.Masks.new_loop0.body sums coins
      iter1 slopes1)
    (iter, slopes)

/-- [ascon_ring_vrf::voleith::masks::{ascon_ring_vrf::voleith::masks::Masks}::new]: loop body 1:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.Masks.new_loop1.body
  (witness : primitives.bits.Bits 19#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (primitives.bits.Bits 19#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (primitives.bits.Bits 19#usize))) (alloc.vec.Vec (primitives.bits.Bits
    19#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some e =>
    let (b, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (primitives.bits.Bits 19#usize)) v e
    let b1 ← primitives.bits.Bits.xor_assign b witness
    let v1 := index_mut_back b1
    ok (cont (iter1, v1))

/-- [ascon_ring_vrf::voleith::masks::{ascon_ring_vrf::voleith::masks::Masks}::new]: loop 1:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.Masks.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (witness : primitives.bits.Bits 19#usize)
  (v : alloc.vec.Vec (primitives.bits.Bits 19#usize)) :
  Result (alloc.vec.Vec (primitives.bits.Bits 19#usize))
  := do
  loop
    (fun (iter1, v1) => voleith.masks.Masks.new_loop1.body witness iter1 v1)
    (iter, v)

/-- [ascon_ring_vrf::voleith::masks::{ascon_ring_vrf::voleith::masks::Masks}::new]: loop body 2:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.Masks.new_loop2.body
  (slopes : Array primitives.field.Gf128 12#usize)
  (zero : Array Std.U64 312#usize) (one : Array Std.U64 312#usize)
  (iter : core.ops.range.Range Std.Usize) (garbled : Array Std.U64 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    312#usize)) (Array Std.U64 312#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done garbled)
  | some e =>
    let i ← Array.index_usize zero e
    let i1 ← Array.index_usize one e
    let i2 ← lift (i ^^^ i1)
    let i3 ← voleith.masks.factors e slopes
    let i4 ← lift (i2 ^^^ i3)
    let a ← Array.update garbled e i4
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::voleith::masks::{ascon_ring_vrf::voleith::masks::Masks}::new]: loop 2:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.Masks.new_loop2
  (iter : core.ops.range.Range Std.Usize)
  (slopes : Array primitives.field.Gf128 12#usize)
  (zero : Array Std.U64 312#usize) (one : Array Std.U64 312#usize)
  (garbled : Array Std.U64 312#usize) :
  Result (Array Std.U64 312#usize)
  := do
  loop
    (fun (iter1, garbled1) => voleith.masks.Masks.new_loop2.body slopes zero
      one iter1 garbled1)
    (iter, garbled)

/-- [ascon_ring_vrf::voleith::masks::{ascon_ring_vrf::voleith::masks::Masks}::new]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.Masks.new
  (h0 : Array Std.U64 4#usize) (sums : voleith.vole.TapeSums)
  (witness : primitives.bits.Bits 19#usize) (coins : Slice Std.U8) :
  Result voleith.masks.Masks
  := do
  let slopes := Array.repeat 12#usize primitives.field.Gf128.ZERO
  let i ← params.MASKS
  let slopes1 ←
    voleith.masks.Masks.new_loop0 { start := 0#usize, «end» := i } sums coins
      slopes
  let labels ← voleith.masks.labels sums
  let s := alloc.vec.Vec.deref labels
  let zero ← oracle.labels h0 s
  let v ←
    voleith.masks.Masks.new_loop1
      { start := 0#usize, «end» := params.PRODUCTS } witness labels
  let s1 := alloc.vec.Vec.deref v
  let one ← oracle.labels h0 s1
  let garbled := Array.repeat 312#usize 0#u64
  let garbled1 ←
    voleith.masks.Masks.new_loop2
      { start := 0#usize, «end» := params.PRODUCTS } slopes1 zero one garbled
  let a ← voleith.masks.combine sums zero
  ok { slopes := slopes1, intercepts := a, garbled := garbled1 }

/-- [ascon_ring_vrf::voleith::masks::tags]: loop body 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.voleith.masks.tags_loop.body
  (garbled : Array Std.U64 312#usize) (challenge : voleith.challenge.Challenge)
  (iter : core.ops.range.Range Std.Usize) (shares : Array Std.U64 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    312#usize)) (Array Std.U64 312#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some e =>
    let i ← Array.index_usize voleith.gadget.tables.CHALLENGE_FORMS e
    let i1 ← voleith.challenge.Challenge.bits challenge
    let i2 ← primitives.bits.apply_form i i1
    if i2 = 1#u64
    then
      let i3 ← Array.index_usize garbled e
      let i4 ← Array.index_usize shares e
      let i5 ← lift (i4 ^^^ i3)
      let a ← Array.update shares e i5
      ok (cont (iter1, a))
    else ok (cont (iter1, shares))

/-- [ascon_ring_vrf::voleith::masks::tags]: loop 0:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.voleith.masks.tags_loop
  (iter : core.ops.range.Range Std.Usize) (garbled : Array Std.U64 312#usize)
  (challenge : voleith.challenge.Challenge) (shares : Array Std.U64 312#usize)
  :
  Result (Array Std.U64 312#usize)
  := do
  loop
    (fun (iter1, shares1) => voleith.masks.tags_loop.body garbled challenge
      iter1 shares1)
    (iter, shares)

/-- [ascon_ring_vrf::voleith::masks::tags]:
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
def _root_.ascon_ring_vrf.voleith.masks.tags
  (h0 : Array Std.U64 4#usize) (sums : voleith.vole.TapeSums)
  (garbled : Array Std.U64 312#usize) (challenge : voleith.challenge.Challenge)
  :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  let sb ← voleith.masks.labels sums
  let s := alloc.vec.Vec.deref sb
  let shares ← oracle.labels h0 s
  let shares1 ←
    voleith.masks.tags_loop { start := 0#usize, «end» := params.PRODUCTS }
      garbled challenge shares
  voleith.masks.combine sums shares1

end ascon_ring_vrf
