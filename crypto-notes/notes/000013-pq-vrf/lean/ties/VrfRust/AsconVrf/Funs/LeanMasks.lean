-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.LeanCrtMod
import VrfRust.AsconVrf.Funs.LeanCrtTables
import VrfRust.AsconVrf.Funs.LeanMod
import VrfRust.AsconVrf.Funs.LeanParams
import VrfRust.AsconVrf.Funs.LeanSalt
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBits
import VrfRust.AsconVrf.Funs.PrimitivesBlock
import VrfRust.AsconVrf.Funs.PrimitivesField
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::lean::masks::values]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.values_loop0_loop0.body
  (params : lean.params.Params) (totals : Slice lean.vole.Share)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (residues : Std.U128)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done residues)
  | some index =>
    let s ← Slice.index_usize totals index
    let i ← Array.index_usize s.masks m
    let i1 ← lift (UScalar.cast .U128 i)
    let ts ← lean.params.Params.tree params index
    let i2 ← i1 <<< ts.first_bit
    let residues1 ← lift (residues ||| i2)
    ok (cont (iter1, residues1))

/-- [ascon_vrf::lean::masks::values]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (params : lean.params.Params)
  (totals : Slice lean.vole.Share) (m : Std.Usize) (residues : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, residues1) => lean.masks.values_loop0_loop0.body params totals
      m iter1 residues1)
    (iter, residues)

/-- [ascon_vrf::lean::masks::values]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.values_loop0.body
  (params : lean.params.Params) (totals : Slice lean.vole.Share)
  (coins : Slice primitives.backend.chosen.Block)
  (lifts : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (masks : Array primitives.field.Gf128 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 12#usize)) (Array primitives.field.Gf128 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some m =>
    let i ← lean.params.Params.tree_count params
    let residues ←
      lean.masks.values_loop0_loop0 { start := 0#usize, «end» := i } params
        totals m 0#u128
    let b ← Slice.index_usize coins m
    let i1 ← primitives.backend.chosen.Block.bits b
    let i2 ← lean.params.Params.challenge_bits params
    let i3 ← 128#usize - i2
    let quotient ← primitives.bits.truncate i1 i3
    let s := alloc.vec.Vec.deref lifts
    let i4 ← primitives.bits.combine s residues
    let g ← primitives.field.Gf128.new i4
    let i5 ← lean.crt.modulus params
    let g1 ← primitives.field.Gf128.new i5
    let g2 ← primitives.field.Gf128.new quotient
    let g3 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g1 g2
    let g4 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g3
    let a ← Array.update masks m g4
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::masks::values]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.values_loop0
  (iter : core.ops.range.Range Std.Usize) (params : lean.params.Params)
  (totals : Slice lean.vole.Share)
  (coins : Slice primitives.backend.chosen.Block)
  (lifts : alloc.vec.Vec Std.U128)
  (masks : Array primitives.field.Gf128 12#usize) :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  loop
    (fun (iter1, masks1) => lean.masks.values_loop0.body params totals coins
      lifts iter1 masks1)
    (iter, masks)

/-- [ascon_vrf::lean::masks::values]:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
def _root_.ascon_vrf.lean.masks.values
  (params : lean.params.Params) (totals : Slice lean.vole.Share)
  (coins : Slice primitives.backend.chosen.Block) :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  let lifts ← lean.crt.lifts params
  let g ← primitives.field.Gf128.ZERO
  let masks := Array.repeat 12#usize g
  let i ← lean.MASKS
  lean.masks.values_loop0 { start := 0#usize, «end» := i } params totals coins
    lifts masks

/-- [ascon_vrf::lean::masks::{ascon_vrf::lean::masks::LabelHash}::of]:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
def _root_.ascon_vrf.lean.masks.LabelHash.of
  (self : lean.masks.LabelHash) (label : primitives.backend.chosen.Block) :
  Result Std.U16
  := do
  let b ← oracle.encrypt128 self.first label
  let b1 ← oracle.encrypt128 self.second label
  let sum ←
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b
      b1
  let i ← primitives.backend.chosen.Block.bits sum
  let i1 ← lean.MASKS
  let i2 ← primitives.bits.truncate i i1
  ok (UScalar.cast .U16 i2)

/-- [ascon_vrf::lean::masks::{ascon_vrf::lean::masks::LabelHash}::new]:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
def _root_.ascon_vrf.lean.masks.LabelHash.new
  (keys : Slice primitives.backend.chosen.Block) (product : Std.Usize) :
  Result lean.masks.LabelHash
  := do
  let i ← 2#usize * product
  let b ← Slice.index_usize keys i
  let a ← oracle.aes128 b
  let i1 ← 2#usize * product
  let i2 ← i1 + 1#usize
  let b1 ← Slice.index_usize keys i2
  let a1 ← oracle.aes128 b1
  ok { first := a, second := a1 }

/-- [ascon_vrf::lean::masks::recombine]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.recombine_loop0_loop0.body
  (shares : Array Std.U16 312#usize) (weights : Array Std.U128 312#usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let i ← Array.index_usize weights e
    let i1 ← Array.index_usize shares e
    let i2 ← lift (UScalar.cast .U128 i1)
    let b ← primitives.bits.bit i2 m
    let i3 ← primitives.bits.mask b
    let i4 ← lift (i &&& i3)
    let sum1 ← lift (sum ^^^ i4)
    ok (cont (iter1, sum1))

/-- [ascon_vrf::lean::masks::recombine]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.recombine_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (shares : Array Std.U16 312#usize)
  (weights : Array Std.U128 312#usize) (m : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => lean.masks.recombine_loop0_loop0.body shares weights
      m iter1 sum1)
    (iter, sum)

/-- [ascon_vrf::lean::masks::recombine]: loop body 3:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.recombine_loop0_loop1_loop0.body
  (rows : Slice lean.vole.Share) (m : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done residue)
  | some t =>
    let i1 ← i + t
    let s ← Slice.index_usize rows i1
    let i2 ← Array.index_usize s.masks m
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i3 <<< t
    let residue1 ← lift (residue ^^^ i4)
    ok (cont (iter1, residue1))

/-- [ascon_vrf::lean::masks::recombine]: loop 3:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.recombine_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : Slice lean.vole.Share)
  (m : Std.Usize) (i : Std.Usize) (residue : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, residue1) => lean.masks.recombine_loop0_loop1_loop0.body rows
      m i iter1 residue1)
    (iter, residue)

/-- [ascon_vrf::lean::masks::recombine]: loop body 2:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.recombine_loop0_loop1.body
  (params : lean.params.Params) (rows : Slice lean.vole.Share)
  (tree_weights : alloc.vec.Vec Std.U128) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some index =>
    let tree ← lean.params.Params.tree params index
    let residue ←
      lean.masks.recombine_loop0_loop1_loop0
        { start := 0#usize, «end» := tree.depth } rows m tree.first_bit 0#u128
    let i ← 2#usize * tree.first_bit
    let start ← i - index
    let i1 ← 2#usize * tree.depth
    let i2 ← start + i1
    let i3 ← i2 - 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U128)
        tree_weights { start, «end» := i3 }
    let i4 ← primitives.bits.combine s residue
    let sum1 ← lift (sum ^^^ i4)
    ok (cont (iter1, sum1))

/-- [ascon_vrf::lean::masks::recombine]: loop 2:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.recombine_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (params : lean.params.Params)
  (rows : Slice lean.vole.Share) (tree_weights : alloc.vec.Vec Std.U128)
  (m : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => lean.masks.recombine_loop0_loop1.body params rows
      tree_weights m iter1 sum1)
    (iter, sum)

/-- [ascon_vrf::lean::masks::recombine]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.recombine_loop0.body
  (params : lean.params.Params) (rows : Slice lean.vole.Share)
  (shares : Array Std.U16 312#usize) (weights : Array Std.U128 312#usize)
  (tree_weights : alloc.vec.Vec Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (tags : Array primitives.field.Gf128 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 12#usize)) (Array primitives.field.Gf128 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some m =>
    let sum ←
      lean.masks.recombine_loop0_loop0
        { start := 0#usize, «end» := lean.crt.PRODUCTS } shares weights m
        0#u128
    let i ← lean.params.Params.tree_count params
    let sum1 ←
      lean.masks.recombine_loop0_loop1 { start := 0#usize, «end» := i } params
        rows tree_weights m sum
    let g ← primitives.field.Gf128.new sum1
    let a ← Array.update tags m g
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::masks::recombine]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.recombine_loop0
  (iter : core.ops.range.Range Std.Usize) (params : lean.params.Params)
  (rows : Slice lean.vole.Share) (shares : Array Std.U16 312#usize)
  (weights : Array Std.U128 312#usize) (tree_weights : alloc.vec.Vec Std.U128)
  (tags : Array primitives.field.Gf128 12#usize) :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  loop
    (fun (iter1, tags1) => lean.masks.recombine_loop0.body params rows shares
      weights tree_weights iter1 tags1)
    (iter, tags)

/-- [ascon_vrf::lean::masks::recombine]:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
def _root_.ascon_vrf.lean.masks.recombine
  (params : lean.params.Params) (rows : Slice lean.vole.Share)
  (shares : Array Std.U16 312#usize) :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  let weights ← lean.crt.product_weights params
  let tree_weights ← lean.crt.tree_weights params
  let g ← primitives.field.Gf128.ZERO
  let tags := Array.repeat 12#usize g
  let i ← lean.MASKS
  lean.masks.recombine_loop0 { start := 0#usize, «end» := i } params rows
    shares weights tree_weights tags

/-- [ascon_vrf::lean::masks::labels]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.labels_loop0.body
  (rows : Slice lean.vole.Share) (iter : core.ops.range.Range Std.Usize)
  (heads : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done heads)
  | some r =>
    let s ← Slice.index_usize rows r
    let a := s.witness
    let i ← Array.index_usize a 0#usize
    let heads1 ← alloc.vec.Vec.push heads i
    ok (cont (iter1, heads1))

/-- [ascon_vrf::lean::masks::labels]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.labels_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : Slice lean.vole.Share)
  (heads : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, heads1) => lean.masks.labels_loop0.body rows iter1 heads1)
    (iter, heads)

/-- [ascon_vrf::lean::masks::labels]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.labels_loop1.body
  (heads : alloc.vec.Vec Std.U128) (forms : Array Std.U128 312#usize)
  (iter : core.ops.range.Range Std.Usize)
  (labels : Array primitives.backend.chosen.Block 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.backend.chosen.Block 312#usize)) (Array
    primitives.backend.chosen.Block 312#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done labels)
  | some e =>
    let s := alloc.vec.Vec.deref heads
    let i ← Array.index_usize forms e
    let i1 ← primitives.bits.combine_vartime s i
    let b ← primitives.backend.chosen.Block.new i1
    let a ← Array.update labels e b
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::masks::labels]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.labels_loop1
  (iter : core.ops.range.Range Std.Usize) (heads : alloc.vec.Vec Std.U128)
  (forms : Array Std.U128 312#usize)
  (labels : Array primitives.backend.chosen.Block 312#usize) :
  Result (Array primitives.backend.chosen.Block 312#usize)
  := do
  loop
    (fun (iter1, labels1) => lean.masks.labels_loop1.body heads forms iter1
      labels1)
    (iter, labels)

/-- [ascon_vrf::lean::masks::labels]:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
def _root_.ascon_vrf.lean.masks.labels
  (params : lean.params.Params) (rows : Slice lean.vole.Share) :
  Result (Array primitives.backend.chosen.Block 312#usize)
  := do
  let i := Slice.len rows
  let heads := alloc.vec.Vec.with_capacity Std.U128 i
  let i1 := Slice.len rows
  let heads1 ←
    lean.masks.labels_loop0 { start := 0#usize, «end» := i1 } rows heads
  let forms ← lean.crt.challenge_forms params
  let b ← primitives.block.Block.ZERO
  let labels := Array.repeat 312#usize b
  lean.masks.labels_loop1 { start := 0#usize, «end» := lean.crt.PRODUCTS }
    heads1 forms labels

/-- [ascon_vrf::lean::masks::garble]: loop body 1:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.garble_loop0_loop0.body
  (masks : Array primitives.field.Gf128 12#usize) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (forms : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some m =>
    let i ← Array.index_usize lean.crt.tables.MASK_FORMS e
    let g ← Array.index_usize masks m
    let i1 ← primitives.field.Gf128.bits g
    let b ← primitives.bits.inner_product i i1
    let i2 ← lift (UScalar.cast_fromBool .U16 b)
    let i3 ← i2 <<< m
    let forms1 ← lift (forms ||| i3)
    ok (cont (iter1, forms1))

/-- [ascon_vrf::lean::masks::garble]: loop 1:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.garble_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (masks : Array primitives.field.Gf128 12#usize) (e : Std.Usize)
  (forms : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, forms1) => lean.masks.garble_loop0_loop0.body masks e iter1
      forms1)
    (iter, forms)

/-- [ascon_vrf::lean::masks::garble]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.garble_loop0.body
  (offset : primitives.backend.chosen.Block)
  (masks : Array primitives.field.Gf128 12#usize)
  (labels : Array primitives.backend.chosen.Block 312#usize)
  (keys : alloc.vec.Vec primitives.backend.chosen.Block)
  (iter : core.ops.range.Range Std.Usize) (shares : Array Std.U16 312#usize)
  (garbled : Array Std.U16 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    312#usize) × (Array Std.U16 312#usize)) ((Array Std.U16 312#usize) × (Array
    Std.U16 312#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shares, garbled))
  | some e =>
    let s := alloc.vec.Vec.deref keys
    let hash ← lean.masks.LabelHash.new s e
    let i ← lean.MASKS
    let forms ←
      lean.masks.garble_loop0_loop0 { start := 0#usize, «end» := i } masks e
        0#u16
    let b ← Array.index_usize labels e
    let i1 ← lean.masks.LabelHash.of hash b
    let shares1 ← Array.update shares e i1
    let i2 ← Array.index_usize shares1 e
    let b1 ← Array.index_usize labels e
    let b2 ←
      primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
        b1 offset
    let i3 ← lean.masks.LabelHash.of hash b2
    let i4 ← lift (i2 ^^^ i3)
    let i5 ← lift (i4 ^^^ forms)
    let a ← Array.update garbled e i5
    ok (cont (iter1, shares1, a))

/-- [ascon_vrf::lean::masks::garble]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.garble_loop0
  (iter : core.ops.range.Range Std.Usize)
  (offset : primitives.backend.chosen.Block)
  (masks : Array primitives.field.Gf128 12#usize)
  (labels : Array primitives.backend.chosen.Block 312#usize)
  (keys : alloc.vec.Vec primitives.backend.chosen.Block)
  (shares : Array Std.U16 312#usize) (garbled : Array Std.U16 312#usize) :
  Result ((Array Std.U16 312#usize) × (Array Std.U16 312#usize))
  := do
  loop
    (fun (iter1, shares1, garbled1) => lean.masks.garble_loop0.body offset
      masks labels keys iter1 shares1 garbled1)
    (iter, shares, garbled)

/-- [ascon_vrf::lean::masks::garble]:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
def _root_.ascon_vrf.lean.masks.garble
  (params : lean.params.Params) (salt : lean.salt.Salt)
  (rows : Slice lean.vole.Share) (offset : primitives.backend.chosen.Block)
  (masks : Array primitives.field.Gf128 12#usize) :
  Result ((Array primitives.field.Gf128 12#usize) × (Array Std.U16 312#usize))
  := do
  let labels ← lean.masks.labels params rows
  let keys ← lean.salt.Salt.label_keys salt lean.crt.PRODUCTS
  let shares := Array.repeat 312#usize 0#u16
  let garbled := Array.repeat 312#usize 0#u16
  let (shares1, garbled1) ←
    lean.masks.garble_loop0 { start := 0#usize, «end» := lean.crt.PRODUCTS }
      offset masks labels keys shares garbled
  let a ← lean.masks.recombine params rows shares1
  ok (a, garbled1)

/-- [ascon_vrf::lean::masks::evaluate]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.masks.evaluate_loop.body
  (garbled : Array Std.U16 312#usize) (challenge : lean.params.Challenge)
  (labels : Array primitives.backend.chosen.Block 312#usize)
  (keys : alloc.vec.Vec primitives.backend.chosen.Block)
  (forms : Array Std.U128 312#usize) (iter : core.ops.range.Range Std.Usize)
  (shares : Array Std.U16 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    312#usize)) (Array Std.U16 312#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some e =>
    let s := alloc.vec.Vec.deref keys
    let lh ← lean.masks.LabelHash.new s e
    let b ← Array.index_usize labels e
    let i ← lean.masks.LabelHash.of lh b
    let (_, index_mut_back) ← Array.index_mut_usize shares e
    let i1 ← Array.index_usize forms e
    let i2 ← lean.params.Challenge.bits challenge
    let b1 ← primitives.bits.inner_product i1 i2
    if b1
    then
      let i3 ← Array.index_usize garbled e
      let shares1 := index_mut_back i
      let i4 ← Array.index_usize shares1 e
      let i5 ← lift (i4 ^^^ i3)
      let a ← Array.update shares1 e i5
      ok (cont (iter1, a))
    else let a := index_mut_back i
         ok (cont (iter1, a))

/-- [ascon_vrf::lean::masks::evaluate]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.masks.evaluate_loop
  (iter : core.ops.range.Range Std.Usize) (garbled : Array Std.U16 312#usize)
  (challenge : lean.params.Challenge)
  (labels : Array primitives.backend.chosen.Block 312#usize)
  (keys : alloc.vec.Vec primitives.backend.chosen.Block)
  (forms : Array Std.U128 312#usize) (shares : Array Std.U16 312#usize) :
  Result (Array Std.U16 312#usize)
  := do
  loop
    (fun (iter1, shares1) => lean.masks.evaluate_loop.body garbled challenge
      labels keys forms iter1 shares1)
    (iter, shares)

/-- [ascon_vrf::lean::masks::evaluate]:
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
def _root_.ascon_vrf.lean.masks.evaluate
  (params : lean.params.Params) (salt : lean.salt.Salt)
  (rows : Slice lean.vole.Share) (garbled : Array Std.U16 312#usize)
  (challenge : lean.params.Challenge) :
  Result (Array primitives.field.Gf128 12#usize)
  := do
  let labels ← lean.masks.labels params rows
  let keys ← lean.salt.Salt.label_keys salt lean.crt.PRODUCTS
  let forms ← lean.crt.challenge_forms params
  let shares := Array.repeat 312#usize 0#u16
  let shares1 ←
    lean.masks.evaluate_loop { start := 0#usize, «end» := lean.crt.PRODUCTS }
      garbled challenge labels keys forms shares
  lean.masks.recombine params rows shares1

end ascon_vrf
