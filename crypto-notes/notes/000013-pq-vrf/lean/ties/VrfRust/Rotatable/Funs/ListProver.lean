-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.ArchBlock
import VrfRust.Rotatable.Funs.ArchPoly
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.FieldGf128
import VrfRust.Rotatable.Funs.ListBitslice
import VrfRust.Rotatable.Funs.ListCircuit
import VrfRust.Rotatable.Funs.ListMultilinear
import VrfRust.Rotatable.Funs.ListRows
import VrfRust.Rotatable.Funs.ListTrace
import VrfRust.Rotatable.Funs.ListWeights
import VrfRust.Rotatable.Funs.VoleChannel
import VrfRust.Rotatable.Funs.VoleRing
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::list::prover::GRID]
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.list.prover.GRID : Std.Usize := 729#usize

/-- [rotatable_vrf::list::prover::inner_product_rounds]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.inner_product_rounds_loop0_loop0.body
  (left : alloc.vec.Vec arch.poly.Gf128)
  (right : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (c0 : arch.poly.Gf128)
  (c2 : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128 ×
    arch.poly.Gf128) (arch.poly.Gf128 × arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c0, c2))
  | some i =>
    let i1 ← 2#usize * i
    let a0 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) left i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) left i3
    let i4 ← 2#usize * i
    let b0 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) right i4
    let i5 ← 2#usize * i
    let i6 ← i5 + 1#usize
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) right i6
    let g ← arch.poly.Gf128.mul a0 b0
    let c01 ← arch.poly.Gf128.add c0 g
    let g1 ← arch.poly.Gf128.add a0 a1
    let g2 ← arch.poly.Gf128.add b0 b1
    let g3 ← arch.poly.Gf128.mul g1 g2
    let c21 ← arch.poly.Gf128.add c2 g3
    ok (cont (iter1, c01, c21))

/-- [rotatable_vrf::list::prover::inner_product_rounds]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.inner_product_rounds_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec arch.poly.Gf128)
  (right : alloc.vec.Vec arch.poly.Gf128) (c0 : arch.poly.Gf128)
  (c2 : arch.poly.Gf128) :
  Result (arch.poly.Gf128 × arch.poly.Gf128)
  := do
  loop
    (fun (iter1, c01, c21) => list.prover.inner_product_rounds_loop0_loop0.body
      left right iter1 c01 c21)
    (iter, c0, c2)

/-- [rotatable_vrf::list::prover::inner_product_rounds]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.inner_product_rounds_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec arch.poly.Gf128)
  (right : alloc.vec.Vec arch.poly.Gf128) (verifier : vole.channel.Sender)
  (point : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128) × vole.channel.Sender ×
    (alloc.vec.Vec arch.poly.Gf128)) ((alloc.vec.Vec arch.poly.Gf128) ×
    (alloc.vec.Vec arch.poly.Gf128) × vole.channel.Sender × (alloc.vec.Vec
    arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right, verifier, point))
  | some _ =>
    let c0 ← field.gf128.Gf128.zero
    let c2 ← field.gf128.Gf128.zero
    let i := alloc.vec.Vec.len left
    let i1 ← i / 2#usize
    let (c01, c21) ←
      list.prover.inner_product_rounds_loop0_loop0
        { start := 0#usize, «end» := i1 } left right c0 c2
    let (t, verifier1) ← vole.channel.Sender.send_two verifier c01 c21
    let left1 ← list.multilinear.fold left t
    let right1 ← list.multilinear.fold right t
    let point1 ← alloc.vec.Vec.push point t
    ok (cont (iter1, left1, right1, verifier1, point1))

/-- [rotatable_vrf::list::prover::inner_product_rounds]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.inner_product_rounds_loop0
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec arch.poly.Gf128)
  (right : alloc.vec.Vec arch.poly.Gf128) (verifier : vole.channel.Sender)
  (point : alloc.vec.Vec arch.poly.Gf128) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128) ×
    vole.channel.Sender × (alloc.vec.Vec arch.poly.Gf128))
  := do
  loop
    (fun (iter1, left1, right1, verifier1, point1) =>
      list.prover.inner_product_rounds_loop0.body iter1 left1 right1 verifier1
      point1)
    (iter, left, right, verifier, point)

/-- [rotatable_vrf::list::prover::inner_product_rounds]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.inner_product_rounds
  (left : alloc.vec.Vec arch.poly.Gf128)
  (right : alloc.vec.Vec arch.poly.Gf128) (verifier : vole.channel.Sender) :
  Result (((alloc.vec.Vec arch.poly.Gf128) × arch.poly.Gf128 × arch.poly.Gf128)
    × vole.channel.Sender)
  := do
  let i := alloc.vec.Vec.len left
  let count ← list.multilinear.variables i
  let i1 ← 1#usize <<< count
  let g ← field.gf128.Gf128.zero
  let left1 ←
    alloc.vec.Vec.resize arch.poly.Gf128.Insts.CoreCloneClone left i1 g
  let i2 ← 1#usize <<< count
  let g1 ← field.gf128.Gf128.zero
  let right1 ←
    alloc.vec.Vec.resize arch.poly.Gf128.Insts.CoreCloneClone right i2 g1
  let point := alloc.vec.Vec.with_capacity arch.poly.Gf128 count
  let (left2, right2, verifier1, point1) ←
    list.prover.inner_product_rounds_loop0 { start := 0#usize, «end» := count }
      left1 right1 verifier point
  let g2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice arch.poly.Gf128)
      left2 0#usize
  let g3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice arch.poly.Gf128)
      right2 0#usize
  ok ((point1, g2, g3), verifier1)

/-- [rotatable_vrf::list::prover::value_at_one]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.value_at_one_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v1 : alloc.vec.Vec arch.poly.Gf128)
  (v2 : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (value : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some gate =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) v gate
    let a1 ← Array.index_usize a 0#usize
    let b ← Array.index_usize a 1#usize
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        arch.poly.Gf128)) v2 a1
    let i1 ← 2#usize * i
    let i2 ← i1 + 1#usize
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v3 i2
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        arch.poly.Gf128)) v2 b
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v4 i4
    let product ← arch.poly.Gf128.mul g g1
    let g2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v1 gate
    let g3 ← arch.poly.Gf128.mul g2 product
    let value1 ← arch.poly.Gf128.add value g3
    ok (cont (iter1, value1))

/-- [rotatable_vrf::list::prover::value_at_one]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.value_at_one_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v1 : alloc.vec.Vec arch.poly.Gf128)
  (v2 : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)) (i : Std.Usize)
  (value : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, value1) => list.prover.value_at_one_loop0_loop0.body v v1 v2 i
      iter1 value1)
    (iter, value)

/-- [rotatable_vrf::list::prover::value_at_one]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.value_at_one_loop0.body
  (summand : list.prover.Summand) (folded : list.prover.Folded)
  (eq : Slice arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (sum : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    arch.poly.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + 1#usize
    let value ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) folded.linear i2
    let i3 := alloc.vec.Vec.len summand.gate_weights
    let value1 ←
      list.prover.value_at_one_loop0_loop0 { start := 0#usize, «end» := i3 }
        summand.gate_operands summand.gate_weights folded.operands i value
    let g ← Slice.index_usize eq i
    let g1 ← arch.poly.Gf128.mul g value1
    let sum1 ← arch.poly.Gf128.add sum g1
    ok (cont (iter1, sum1))

/-- [rotatable_vrf::list::prover::value_at_one]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.value_at_one_loop0
  (iter : core.ops.range.Range Std.Usize) (summand : list.prover.Summand)
  (folded : list.prover.Folded) (eq : Slice arch.poly.Gf128)
  (sum : arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  loop
    (fun (iter1, sum1) => list.prover.value_at_one_loop0.body summand folded eq
      iter1 sum1)
    (iter, sum)

/-- [rotatable_vrf::list::prover::value_at_one]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.value_at_one
  (summand : list.prover.Summand) (folded : list.prover.Folded)
  (eq : Slice arch.poly.Gf128) :
  Result arch.poly.Gf128
  := do
  let sum ← field.gf128.Gf128.zero
  let i := Slice.len eq
  list.prover.value_at_one_loop0 { start := 0#usize, «end» := i } summand
    folded eq sum

/-- [rotatable_vrf::list::prover::product_ends]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.product_ends_loop.body
  (eq : Slice arch.poly.Gf128) (a : Slice arch.poly.Gf128)
  (b : Slice arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (at_zero : arch.poly.Unreduced) (at_infinity : arch.poly.Unreduced) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Unreduced ×
    arch.poly.Unreduced) (arch.poly.Unreduced × arch.poly.Unreduced))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (at_zero, at_infinity))
  | some i =>
    let i1 ← 2#usize * i
    let a0 ← Slice.index_usize a i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let a1 ← Slice.index_usize a i3
    let i4 ← 2#usize * i
    let b0 ← Slice.index_usize b i4
    let i5 ← 2#usize * i
    let i6 ← i5 + 1#usize
    let b1 ← Slice.index_usize b i6
    let g ← Slice.index_usize eq i
    let g1 ← arch.poly.Gf128.mul a0 b0
    let at_zero1 ← arch.poly.Unreduced.add_product at_zero g g1
    let g2 ← Slice.index_usize eq i
    let g3 ← arch.poly.Gf128.add a0 a1
    let g4 ← arch.poly.Gf128.add b0 b1
    let g5 ← arch.poly.Gf128.mul g3 g4
    let at_infinity1 ← arch.poly.Unreduced.add_product at_infinity g2 g5
    ok (cont (iter1, at_zero1, at_infinity1))

/-- [rotatable_vrf::list::prover::product_ends]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.product_ends_loop
  (iter : core.ops.range.Range Std.Usize) (eq : Slice arch.poly.Gf128)
  (a : Slice arch.poly.Gf128) (b : Slice arch.poly.Gf128)
  (at_zero : arch.poly.Unreduced) (at_infinity : arch.poly.Unreduced) :
  Result (arch.poly.Unreduced × arch.poly.Unreduced)
  := do
  loop
    (fun (iter1, at_zero1, at_infinity1) => list.prover.product_ends_loop.body
      eq a b iter1 at_zero1 at_infinity1)
    (iter, at_zero, at_infinity)

/-- [rotatable_vrf::list::prover::product_ends]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.product_ends
  (a : Slice arch.poly.Gf128) (b : Slice arch.poly.Gf128)
  (eq : Slice arch.poly.Gf128) :
  Result (arch.poly.Gf128 × arch.poly.Gf128)
  := do
  let i := Slice.len eq
  let i1 ← 2#usize * i
  let a1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      arch.poly.Gf128) a { «end» := i1 }
  let i2 := Slice.len eq
  let i3 ← 2#usize * i2
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      arch.poly.Gf128) b { «end» := i3 }
  let at_zero ← arch.poly.Unreduced.zero
  let at_infinity ← arch.poly.Unreduced.zero
  let i4 := Slice.len eq
  let (at_zero1, at_infinity1) ←
    list.prover.product_ends_loop { start := 0#usize, «end» := i4 } eq a1 b1
      at_zero at_infinity
  let g ← arch.poly.Unreduced.reduce at_zero1
  let g1 ← arch.poly.Unreduced.reduce at_infinity1
  ok (g, g1)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Claim}::round]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.Claim.round
  (self : list.prover.Claim) («variable» : Std.Usize)
  (values : Array arch.poly.Gf128 3#usize) (verifier : vole.channel.Sender) :
  Result (arch.poly.Gf128 × list.prover.Claim × vole.channel.Sender)
  := do
  let c0 ← Array.index_usize values 0#usize
  let at_one ← Array.index_usize values 1#usize
  let c2 ← Array.index_usize values 2#usize
  let coordinate ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice arch.poly.Gf128)
      self.point «variable»
  let b ← field.gf128.Gf128.is_zero coordinate
  let c1 ←
    if b
    then do
         let g ← arch.poly.Gf128.add c0 at_one
         arch.poly.Gf128.add g c2
    else
      do
      let g ← arch.poly.Gf128.add self.value c0
      let g1 ← field.gf128.Gf128.invert coordinate
      let g2 ← arch.poly.Gf128.mul g g1
      arch.poly.Gf128.add g2 c2
  let (t, verifier1) ← vole.channel.Sender.send_two verifier c1 c2
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      arch.poly.Gf128) self.point «variable»
  let g ← arch.poly.Gf128.mul t c2
  let g1 ← arch.poly.Gf128.add c1 g
  let g2 ← arch.poly.Gf128.mul t g1
  let g3 ← arch.poly.Gf128.add c0 g2
  let v := index_mut_back t
  ok (t, { point := v, value := g3 }, verifier1)

/-- [rotatable_vrf::list::prover::field_rounds]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.field_rounds_loop0_loop0.body
  (folded : list.prover.Folded) (eq : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (c0 : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128)
    (list.prover.Folded × arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (folded, c0))
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq i
    let i1 ← 2#usize * i
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) folded.linear i1
    let g2 ← arch.poly.Gf128.mul g g1
    let c01 ← arch.poly.Gf128.add c0 g2
    ok (cont (iter1, c01))

/-- [rotatable_vrf::list::prover::field_rounds]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.field_rounds_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (folded : list.prover.Folded)
  (eq : alloc.vec.Vec arch.poly.Gf128) (c0 : arch.poly.Gf128) :
  Result (list.prover.Folded × arch.poly.Gf128)
  := do
  loop
    (fun (iter1, c01) => list.prover.field_rounds_loop0_loop0.body folded eq
      iter1 c01)
    (iter, c0)

/-- [rotatable_vrf::list::prover::field_rounds]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.field_rounds_loop0_loop1.body
  (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v1 : alloc.vec.Vec arch.poly.Gf128) (folded : list.prover.Folded)
  (eq : alloc.vec.Vec arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (c0 : arch.poly.Gf128) (c2 : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128 ×
    arch.poly.Gf128) (list.prover.Folded × arch.poly.Gf128 × arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (folded, c0, c2))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) v i
    let a1 ← Array.index_usize a 0#usize
    let b ← Array.index_usize a 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        arch.poly.Gf128)) folded.operands a1
    let s := alloc.vec.Vec.deref v2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        arch.poly.Gf128)) folded.operands b
    let s1 := alloc.vec.Vec.deref v3
    let s2 := alloc.vec.Vec.deref eq
    let (zero, infinity) ← list.prover.product_ends s s1 s2
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v1 i
    let g1 ← arch.poly.Gf128.mul g zero
    let c01 ← arch.poly.Gf128.add c0 g1
    let g2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v1 i
    let g3 ← arch.poly.Gf128.mul g2 infinity
    let c21 ← arch.poly.Gf128.add c2 g3
    ok (cont (iter1, c01, c21))

/-- [rotatable_vrf::list::prover::field_rounds]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.field_rounds_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v1 : alloc.vec.Vec arch.poly.Gf128) (folded : list.prover.Folded)
  (eq : alloc.vec.Vec arch.poly.Gf128) (c0 : arch.poly.Gf128)
  (c2 : arch.poly.Gf128) :
  Result (list.prover.Folded × arch.poly.Gf128 × arch.poly.Gf128)
  := do
  loop
    (fun (iter1, c01, c21) => list.prover.field_rounds_loop0_loop1.body v v1
      folded eq iter1 c01 c21)
    (iter, c0, c2)

/-- [rotatable_vrf::list::prover::field_rounds]: loop body 3:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.field_rounds_loop0_loop2.body
  (t : arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec arch.poly.Gf128))) (alloc.vec.Vec (alloc.vec.Vec
    arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec arch.poly.Gf128)) v i
    let v2 ← list.multilinear.fold v1 t
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [rotatable_vrf::list::prover::field_rounds]: loop 3:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.field_rounds_loop0_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)) (t : arch.poly.Gf128) :
  Result (alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128))
  := do
  loop
    (fun (iter1, v1) => list.prover.field_rounds_loop0_loop2.body t iter1 v1)
    (iter, v)

/-- [rotatable_vrf::list::prover::field_rounds]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.field_rounds_loop0.body
  (summand : list.prover.Summand) (iter : core.ops.range.Range Std.Usize)
  (folded : list.prover.Folded) (claim : list.prover.Claim)
  (verifier : vole.channel.Sender) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.prover.Folded ×
    list.prover.Claim × vole.channel.Sender) (list.prover.Folded ×
    list.prover.Claim × vole.channel.Sender))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (folded, claim, verifier))
  | some «variable» =>
    let i ← «variable» + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        arch.poly.Gf128) claim.point { start := i }
    let eq ← list.multilinear.eq_table s
    let c0 ← field.gf128.Gf128.zero
    let c2 ← field.gf128.Gf128.zero
    let i1 := alloc.vec.Vec.len eq
    let (folded1, c01) ←
      list.prover.field_rounds_loop0_loop0 { start := 0#usize, «end» := i1 }
        folded eq c0
    let i2 := alloc.vec.Vec.len summand.gate_weights
    let (folded2, c02, c21) ←
      list.prover.field_rounds_loop0_loop1 { start := 0#usize, «end» := i2 }
        summand.gate_operands summand.gate_weights folded1 eq c01 c2
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) claim.point «variable»
    let b ← field.gf128.Gf128.is_zero g
    let at_one ←
      if b
      then
        let s1 := alloc.vec.Vec.deref eq
        list.prover.value_at_one summand folded2 s1
      else field.gf128.Gf128.zero
    let (t, claim1, verifier1) ←
      list.prover.Claim.round claim «variable»
        (Array.make 3#usize [ c02, at_one, c21 ]) verifier
    let v ← list.multilinear.fold folded2.linear t
    let i3 := alloc.vec.Vec.len folded2.operands
    let v1 ←
      list.prover.field_rounds_loop0_loop2 { start := 0#usize, «end» := i3 }
        folded2.operands t
    ok (cont (iter1, { operands := v1, linear := v }, claim1, verifier1))

/-- [rotatable_vrf::list::prover::field_rounds]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.field_rounds_loop0
  (iter : core.ops.range.Range Std.Usize) (summand : list.prover.Summand)
  (folded : list.prover.Folded) (claim : list.prover.Claim)
  (verifier : vole.channel.Sender) :
  Result (list.prover.Folded × list.prover.Claim × vole.channel.Sender)
  := do
  loop
    (fun (iter1, folded1, claim1, verifier1) =>
      list.prover.field_rounds_loop0.body summand iter1 folded1 claim1
      verifier1)
    (iter, folded, claim, verifier)

/-- [rotatable_vrf::list::prover::field_rounds]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.field_rounds
  (summand : list.prover.Summand) (folded : list.prover.Folded)
  (claim : list.prover.Claim) (verifier : vole.channel.Sender) :
  Result (list.prover.Folded × list.prover.Claim × vole.channel.Sender)
  := do
  let i := alloc.vec.Vec.len claim.point
  list.prover.field_rounds_loop0
    { start := list.rows.CHUNK_VARIABLES, «end» := i } summand folded claim
    verifier

/-- [rotatable_vrf::list::prover::fold_grid]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.fold_grid_loop.body
  (grid : Slice arch.poly.Gf128) (t : arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec arch.poly.Gf128)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 3#usize * i
    let zero ← Slice.index_usize grid i1
    let i2 ← 3#usize * i
    let i3 ← i2 + 1#usize
    let one ← Slice.index_usize grid i3
    let i4 ← 3#usize * i
    let i5 ← i4 + 2#usize
    let infinity ← Slice.index_usize grid i5
    let g ← arch.poly.Gf128.add zero one
    let g1 ← arch.poly.Gf128.add g infinity
    let g2 ← arch.poly.Gf128.mul t infinity
    let slope ← arch.poly.Gf128.add g1 g2
    let g3 ← arch.poly.Gf128.mul t slope
    let g4 ← arch.poly.Gf128.add zero g3
    let out1 ← alloc.vec.Vec.push out g4
    ok (cont (iter1, out1))

/-- [rotatable_vrf::list::prover::fold_grid]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.fold_grid_loop
  (iter : core.ops.range.Range Std.Usize) (grid : Slice arch.poly.Gf128)
  (t : arch.poly.Gf128) (out : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, out1) => list.prover.fold_grid_loop.body grid t iter1 out1)
    (iter, out)

/-- [rotatable_vrf::list::prover::fold_grid]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.fold_grid
  (grid : Slice arch.poly.Gf128) (t : arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let i := Slice.len grid
  let i1 ← i / 3#usize
  let out := alloc.vec.Vec.with_capacity arch.poly.Gf128 i1
  let i2 := Slice.len grid
  let i3 ← i2 / 3#usize
  list.prover.fold_grid_loop { start := 0#usize, «end» := i3 } grid t out

/-- [rotatable_vrf::list::prover::grid_index]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.grid_index_loop.body
  (corner : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (index : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done index)
  | some i =>
    let i1 ← 3#usize * index
    let i2 ← list.rows.CHUNK_VARIABLES - 1#usize
    let i3 ← i2 - i
    let i4 ← corner >>> i3
    let i5 ← lift (i4 &&& 1#usize)
    let index1 ← i1 + i5
    ok (cont (iter1, index1))

/-- [rotatable_vrf::list::prover::grid_index]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.grid_index_loop
  (iter : core.ops.range.Range Std.Usize) (corner : Std.Usize)
  (index : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, index1) => list.prover.grid_index_loop.body corner iter1
      index1)
    (iter, index)

/-- [rotatable_vrf::list::prover::grid_index]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.prover.grid_index (corner : Std.Usize) : Result Std.Usize := do
  list.prover.grid_index_loop
    { start := 0#usize, «end» := list.rows.CHUNK_VARIABLES } corner 0#usize

/-- [rotatable_vrf::list::prover::grid_rounds]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.grid_rounds_loop0_loop0.body
  (grid : alloc.vec.Vec arch.poly.Gf128) (eq : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (c0 : arch.poly.Gf128)
  (at_one : arch.poly.Gf128) (c2 : arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arch.poly.Gf128 ×
    arch.poly.Gf128 × arch.poly.Gf128) (arch.poly.Gf128 × arch.poly.Gf128 ×
    arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c0, at_one, c2))
  | some corner =>
    let i ← list.prover.grid_index corner
    let line ← 3#usize * i
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq corner
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) grid line
    let g2 ← arch.poly.Gf128.mul g g1
    let c01 ← arch.poly.Gf128.add c0 g2
    let g3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq corner
    let i1 ← line + 1#usize
    let g4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) grid i1
    let g5 ← arch.poly.Gf128.mul g3 g4
    let at_one1 ← arch.poly.Gf128.add at_one g5
    let g6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq corner
    let i2 ← line + 2#usize
    let g7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) grid i2
    let g8 ← arch.poly.Gf128.mul g6 g7
    let c21 ← arch.poly.Gf128.add c2 g8
    ok (cont (iter1, c01, at_one1, c21))

/-- [rotatable_vrf::list::prover::grid_rounds]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.grid_rounds_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (grid : alloc.vec.Vec arch.poly.Gf128) (eq : alloc.vec.Vec arch.poly.Gf128)
  (c0 : arch.poly.Gf128) (at_one : arch.poly.Gf128) (c2 : arch.poly.Gf128) :
  Result (arch.poly.Gf128 × arch.poly.Gf128 × arch.poly.Gf128)
  := do
  loop
    (fun (iter1, c01, at_one1, c21) => list.prover.grid_rounds_loop0_loop0.body
      grid eq iter1 c01 at_one1 c21)
    (iter, c0, at_one, c2)

/-- [rotatable_vrf::list::prover::grid_rounds]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.grid_rounds_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (grid : alloc.vec.Vec arch.poly.Gf128) (claim : list.prover.Claim)
  (verifier : vole.channel.Sender) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128) × list.prover.Claim × vole.channel.Sender)
    (list.prover.Claim × vole.channel.Sender))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (claim, verifier))
  | some «variable» =>
    let i ← «variable» + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        arch.poly.Gf128) claim.point
        { start := i, «end» := list.rows.CHUNK_VARIABLES }
    let eq ← list.multilinear.eq_table s
    let c0 ← field.gf128.Gf128.zero
    let at_one ← field.gf128.Gf128.zero
    let c2 ← field.gf128.Gf128.zero
    let i1 := alloc.vec.Vec.len eq
    let (c01, at_one1, c21) ←
      list.prover.grid_rounds_loop0_loop0 { start := 0#usize, «end» := i1 }
        grid eq c0 at_one c2
    let (t, claim1, verifier1) ←
      list.prover.Claim.round claim «variable»
        (Array.make 3#usize [ c01, at_one1, c21 ]) verifier
    let s1 := alloc.vec.Vec.deref grid
    let grid1 ← list.prover.fold_grid s1 t
    ok (cont (iter1, grid1, claim1, verifier1))

/-- [rotatable_vrf::list::prover::grid_rounds]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.grid_rounds_loop0
  (iter : core.ops.range.Range Std.Usize)
  (grid : alloc.vec.Vec arch.poly.Gf128) (claim : list.prover.Claim)
  (verifier : vole.channel.Sender) :
  Result (list.prover.Claim × vole.channel.Sender)
  := do
  loop
    (fun (iter1, grid1, claim1, verifier1) =>
      list.prover.grid_rounds_loop0.body iter1 grid1 claim1 verifier1)
    (iter, grid, claim, verifier)

/-- [rotatable_vrf::list::prover::grid_rounds]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[reducible]
def _root_.rotatable_vrf.list.prover.grid_rounds
  (grid : alloc.vec.Vec arch.poly.Gf128) (claim : list.prover.Claim)
  (verifier : vole.channel.Sender) :
  Result (list.prover.Claim × vole.channel.Sender)
  := do
  list.prover.grid_rounds_loop0
    { start := 0#usize, «end» := list.rows.CHUNK_VARIABLES } grid claim
    verifier

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::factors]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.factors_loop.body
  (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v1 : alloc.vec.Vec arch.poly.Gf128) (folded : list.prover.Folded)
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec arch.poly.Gf128)
  (right : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128)) ((alloc.vec.Vec
    arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) v i
    let a1 ← Array.index_usize a 0#usize
    let b ← Array.index_usize a 1#usize
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v1 i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        arch.poly.Gf128)) folded.operands a1
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v2 0#usize
    let g2 ← arch.poly.Gf128.mul g g1
    let left1 ← alloc.vec.Vec.push left g2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        arch.poly.Gf128)) folded.operands b
    let g3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v3 0#usize
    let right1 ← alloc.vec.Vec.push right g3
    ok (cont (iter1, left1, right1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::factors]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.factors_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v1 : alloc.vec.Vec arch.poly.Gf128) (folded : list.prover.Folded)
  (left : alloc.vec.Vec arch.poly.Gf128)
  (right : alloc.vec.Vec arch.poly.Gf128) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128))
  := do
  loop
    (fun (iter1, left1, right1) => list.prover.Summand.factors_loop.body v v1
      folded iter1 left1 right1)
    (iter, left, right)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::factors]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.Summand.factors
  (self : list.prover.Summand) (folded : list.prover.Folded) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × (alloc.vec.Vec arch.poly.Gf128))
  := do
  let i := alloc.vec.Vec.len self.gate_weights
  list.prover.Summand.factors_loop { start := 0#usize, «end» := i }
    self.gate_operands self.gate_weights folded (alloc.vec.Vec.new
    arch.poly.Gf128) (alloc.vec.Vec.new arch.poly.Gf128)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_linear]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.fold_linear_loop0_loop0.body
  (eq : Slice arch.poly.Gf128) (block : Std.Usize)
  (values : Array arch.poly.Gf128 512#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array arch.poly.Unreduced 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.poly.Unreduced 512#usize)) (Array arch.poly.Unreduced 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (u, index_mut_back) ← Array.index_mut_usize sums i
    let g ← Slice.index_usize eq block
    let g1 ← Array.index_usize values i
    let u1 ← arch.poly.Unreduced.add_product u g g1
    let a := index_mut_back u1
    ok (cont (iter1, a))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_linear]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.fold_linear_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (eq : Slice arch.poly.Gf128)
  (sums : Array arch.poly.Unreduced 512#usize) (block : Std.Usize)
  (values : Array arch.poly.Gf128 512#usize) :
  Result (Array arch.poly.Unreduced 512#usize)
  := do
  loop
    (fun (iter1, sums1) => list.prover.Summand.fold_linear_loop0_loop0.body eq
      block values iter1 sums1)
    (iter, sums)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_linear]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.fold_linear_loop0.body
  (self : list.prover.Summand) (chunk : Std.Usize) (eq : Slice arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array arch.poly.Unreduced 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.poly.Unreduced 512#usize)) (Array arch.poly.Unreduced 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some block =>
    let i ← chunk * list.rows.CHUNK_BLOCKS
    let i1 ← i + block
    let values ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        arch.poly.Gf128 512#usize)) self.linear i1
    let sums1 ←
      list.prover.Summand.fold_linear_loop0_loop0
        { start := 0#usize, «end» := list.bitslice.BLOCK_ROWS } eq sums block
        values
    ok (cont (iter1, sums1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_linear]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.fold_linear_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.prover.Summand)
  (chunk : Std.Usize) (eq : Slice arch.poly.Gf128)
  (sums : Array arch.poly.Unreduced 512#usize) :
  Result (Array arch.poly.Unreduced 512#usize)
  := do
  loop
    (fun (iter1, sums1) => list.prover.Summand.fold_linear_loop0.body self
      chunk eq iter1 sums1)
    (iter, sums)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_linear]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.fold_linear_loop1.body
  (sums : Array arch.poly.Unreduced 512#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec arch.poly.Gf128)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let u ← Array.index_usize sums i
    let g ← arch.poly.Unreduced.reduce u
    let out1 ← alloc.vec.Vec.push out g
    ok (cont (iter1, out1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_linear]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.fold_linear_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec arch.poly.Gf128)
  (sums : Array arch.poly.Unreduced 512#usize) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, out1) => list.prover.Summand.fold_linear_loop1.body sums iter1
      out1)
    (iter, out)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_linear]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.Summand.fold_linear
  (self : list.prover.Summand) (chunk : Std.Usize) (eq : Slice arch.poly.Gf128)
  (out : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let u ← arch.poly.Unreduced.zero
  let sums := Array.repeat 512#usize u
  let sums1 ←
    list.prover.Summand.fold_linear_loop0
      { start := 0#usize, «end» := list.rows.CHUNK_BLOCKS } self chunk eq sums
  list.prover.Summand.fold_linear_loop1
    { start := 0#usize, «end» := list.bitslice.BLOCK_ROWS } out sums1

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec arch.poly.Gf128))) (alloc.vec.Vec (alloc.vec.Vec
    arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec arch.poly.Gf128)) v i
    let v2 ← alloc.vec.Vec.clear Global v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)) :
  Result (alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128))
  := do
  loop
    (fun (iter1, v1) => list.prover.Summand.fold_chunks_loop0.body iter1 v1)
    (iter, v)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop body 3:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop1_loop0_loop0.body
  (values : alloc.vec.Vec arch.block.Block) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (by_operand : alloc.vec.Vec (Array arch.block.Block 65#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    arch.block.Block 65#usize))) (alloc.vec.Vec (Array arch.block.Block
    65#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done by_operand)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.block.Block) values i
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        arch.block.Block 65#usize)) by_operand i
    let a1 ← Array.update a block b
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop 3:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (by_operand : alloc.vec.Vec (Array arch.block.Block 65#usize))
  (values : alloc.vec.Vec arch.block.Block) (block : Std.Usize) :
  Result (alloc.vec.Vec (Array arch.block.Block 65#usize))
  := do
  loop
    (fun (iter1, by_operand1) =>
      list.prover.Summand.fold_chunks_loop1_loop0_loop0.body values block iter1
      by_operand1)
    (iter, by_operand)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop1_loop0.body
  (v : alloc.vec.Vec Std.Usize) (trace : list.trace.Trace) (count : Std.Usize)
  (chunk : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (by_operand : alloc.vec.Vec (Array arch.block.Block 65#usize))
  (values : alloc.vec.Vec arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    arch.block.Block 65#usize)) × (alloc.vec.Vec arch.block.Block))
    ((alloc.vec.Vec (Array arch.block.Block 65#usize)) × (alloc.vec.Vec
    arch.block.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (by_operand, values))
  | some block =>
    let values1 ← alloc.vec.Vec.clear Global values
    let i ← chunk * list.rows.CHUNK_BLOCKS
    let i1 ← i + block
    let s := alloc.vec.Vec.deref v
    let values2 ← list.trace.Trace.read trace i1 s values1
    let by_operand1 ←
      list.prover.Summand.fold_chunks_loop1_loop0_loop0
        { start := 0#usize, «end» := count } by_operand values2 block
    ok (cont (iter1, by_operand1, values2))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (trace : list.trace.Trace) (count : Std.Usize)
  (by_operand : alloc.vec.Vec (Array arch.block.Block 65#usize))
  (values : alloc.vec.Vec arch.block.Block) (chunk : Std.Usize) :
  Result ((alloc.vec.Vec (Array arch.block.Block 65#usize)) × (alloc.vec.Vec
    arch.block.Block))
  := do
  loop
    (fun (iter1, by_operand1, values1) =>
      list.prover.Summand.fold_chunks_loop1_loop0.body v trace count chunk
      iter1 by_operand1 values1)
    (iter, by_operand, values)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop body 4:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop1_loop1.body
  (combination : list.bitslice.Combination)
  (by_operand : alloc.vec.Vec (Array arch.block.Block 65#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128))
  (tables : list.bitslice.Tables) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec arch.poly.Gf128)) × list.bitslice.Tables) ((alloc.vec.Vec
    (alloc.vec.Vec arch.poly.Gf128)) × list.bitslice.Tables))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, tables))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        arch.block.Block 65#usize)) by_operand i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice arch.block.Block)) a
        { «end» := list.rows.CHUNK_BLOCKS }
    let (sums, tables1) ←
      list.bitslice.Combination.evaluate combination tables s
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec arch.poly.Gf128)) v i
    let s1 ← lift (Array.to_slice sums)
    let v2 ←
      alloc.vec.Vec.extend_from_slice arch.poly.Gf128.Insts.CoreCloneClone v1
        s1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3, tables1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop 4:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128))
  (combination : list.bitslice.Combination) (tables : list.bitslice.Tables)
  (by_operand : alloc.vec.Vec (Array arch.block.Block 65#usize)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)) ×
    list.bitslice.Tables)
  := do
  loop
    (fun (iter1, v1, tables1) =>
      list.prover.Summand.fold_chunks_loop1_loop1.body combination by_operand
      iter1 v1 tables1)
    (iter, v, tables)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop1.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v2 : alloc.vec.Vec arch.poly.Gf128)
  (v3 : alloc.vec.Vec (Array arch.poly.Gf128 512#usize))
  (trace : list.trace.Trace) (eq : alloc.vec.Vec arch.poly.Gf128)
  (combination : list.bitslice.Combination) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128))
  (v5 : alloc.vec.Vec arch.poly.Gf128) (tables : list.bitslice.Tables)
  (by_operand : alloc.vec.Vec (Array arch.block.Block 65#usize))
  (values : alloc.vec.Vec arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec arch.poly.Gf128)) × (alloc.vec.Vec arch.poly.Gf128) ×
    list.bitslice.Tables × (alloc.vec.Vec (Array arch.block.Block 65#usize)) ×
    (alloc.vec.Vec arch.block.Block)) ((alloc.vec.Vec (alloc.vec.Vec
    arch.poly.Gf128)) × (alloc.vec.Vec arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v4, v5))
  | some chunk =>
    let (by_operand1, values1) ←
      list.prover.Summand.fold_chunks_loop1_loop0
        { start := 0#usize, «end» := list.rows.CHUNK_BLOCKS } v trace count
        by_operand values chunk
    let (v6, tables1) ←
      list.prover.Summand.fold_chunks_loop1_loop1
        { start := 0#usize, «end» := count } v4 combination tables by_operand1
    let s := alloc.vec.Vec.deref eq
    let v7 ←
      list.prover.Summand.fold_linear
        { operands := v, gate_operands := v1, gate_weights := v2, linear := v3
        } chunk s v5
    ok (cont (iter1, v6, v7, tables1, by_operand1, values1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v2 : alloc.vec.Vec arch.poly.Gf128)
  (v3 : alloc.vec.Vec (Array arch.poly.Gf128 512#usize))
  (trace : list.trace.Trace)
  (v4 : alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128))
  (v5 : alloc.vec.Vec arch.poly.Gf128) (eq : alloc.vec.Vec arch.poly.Gf128)
  (combination : list.bitslice.Combination) (tables : list.bitslice.Tables)
  (count : Std.Usize)
  (by_operand : alloc.vec.Vec (Array arch.block.Block 65#usize))
  (values : alloc.vec.Vec arch.block.Block) :
  Result ((alloc.vec.Vec (alloc.vec.Vec arch.poly.Gf128)) × (alloc.vec.Vec
    arch.poly.Gf128))
  := do
  loop
    (fun (iter1, v6, v7, tables1, by_operand1, values1) =>
      list.prover.Summand.fold_chunks_loop1.body v v1 v2 v3 trace eq
      combination count iter1 v6 v7 tables1 by_operand1 values1)
    (iter, v4, v5, tables, by_operand, values)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::fold_chunks]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.Summand.fold_chunks
  (self : list.prover.Summand) (trace : list.trace.Trace)
  (point : Slice arch.poly.Gf128) (folded : list.prover.Folded) :
  Result list.prover.Folded
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      arch.poly.Gf128) point { «end» := list.rows.CHUNK_VARIABLES }
  let eq ← list.multilinear.eq_table s
  let s1 := alloc.vec.Vec.deref eq
  let combination ← list.bitslice.Combination.new s1
  let tables ← list.bitslice.Tables.new
  let count := alloc.vec.Vec.len self.operands
  let b ← arch.block.Block.splat 0#u64
  let a := Array.repeat 65#usize b
  let by_operand ←
    alloc.vec.from_elem (core.clone.CloneArray 65#usize
      arch.block.Block.Insts.CoreCloneClone) a count
  let values := alloc.vec.Vec.with_capacity arch.block.Block count
  let v ← alloc.vec.Vec.clear Global folded.linear
  let v1 ←
    alloc.vec.Vec.resize (core.clone.CloneallocvecVec
      arch.poly.Gf128.Insts.CoreCloneClone) folded.operands count
      (alloc.vec.Vec.new arch.poly.Gf128)
  let v2 ←
    list.prover.Summand.fold_chunks_loop0 { start := 0#usize, «end» := count }
      v1
  let i := alloc.vec.Vec.len self.linear
  let i1 ← i / list.rows.CHUNK_BLOCKS
  let (v3, v4) ←
    list.prover.Summand.fold_chunks_loop1 { start := 0#usize, «end» := i1 }
      self.operands self.gate_operands self.gate_weights self.linear trace v2 v
      eq combination tables count by_operand values
  ok { operands := v3, linear := v4 }

/-- [rotatable_vrf::list::prover::slopes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.slopes_loop.body
  (at_zero : Slice arch.block.Block) (at_one : Slice arch.block.Block)
  (iter : core.ops.range.Range Std.Usize) (out : Slice arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    arch.block.Block)) (Slice arch.block.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize at_zero i
    let b1 ← Slice.index_usize at_one i
    let b2 ← arch.block.Block.xor b b1
    let s ← Slice.update out i b2
    ok (cont (iter1, s))

/-- [rotatable_vrf::list::prover::slopes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.slopes_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice arch.block.Block)
  (at_zero : Slice arch.block.Block) (at_one : Slice arch.block.Block) :
  Result (Slice arch.block.Block)
  := do
  loop
    (fun (iter1, out1) => list.prover.slopes_loop.body at_zero at_one iter1
      out1)
    (iter, out)

/-- [rotatable_vrf::list::prover::slopes]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.slopes
  (at_zero : Slice arch.block.Block) (at_one : Slice arch.block.Block)
  (out : Slice arch.block.Block) :
  Result (Slice arch.block.Block)
  := do
  let i := Slice.len out
  let at_zero1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      arch.block.Block) at_zero { «end» := i }
  let i1 := Slice.len out
  let at_one1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      arch.block.Block) at_one { «end» := i1 }
  let i2 := Slice.len out
  list.prover.slopes_loop { start := 0#usize, «end» := i2 } out at_zero1
    at_one1

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::multiply]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.multiply_loop.body
  (self : list.prover.Summand) (operands : Slice arch.block.Block)
  (iter : core.ops.range.Range Std.Usize) (outputs : Slice arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    arch.block.Block)) (Slice arch.block.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outputs)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) self.gate_operands i
    let a1 ← Array.index_usize a 0#usize
    let b ← Array.index_usize a 1#usize
    let b1 ← Slice.index_usize operands a1
    let b2 ← Slice.index_usize operands b
    let b3 ← arch.block.Block.and b1 b2
    let s ← Slice.update outputs i b3
    ok (cont (iter1, s))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::multiply]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.multiply_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.prover.Summand)
  (operands : Slice arch.block.Block) (outputs : Slice arch.block.Block) :
  Result (Slice arch.block.Block)
  := do
  loop
    (fun (iter1, outputs1) => list.prover.Summand.multiply_loop.body self
      operands iter1 outputs1)
    (iter, outputs)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::multiply]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.Summand.multiply
  (self : list.prover.Summand) (operands : Slice arch.block.Block)
  (outputs : Slice arch.block.Block) :
  Result (Slice arch.block.Block)
  := do
  let i := Slice.len outputs
  list.prover.Summand.multiply_loop { start := 0#usize, «end» := i } self
    operands outputs

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::products]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.Summand.products
  (self : list.prover.Summand) (weights : list.bitslice.Combination)
  (tables : list.bitslice.Tables) (outputs : Slice arch.block.Block)
  (corners : Slice arch.block.Block) (spare : Slice arch.block.Block)
  (sums : Slice list.bitslice.Planes) :
  Result (list.bitslice.Tables × (Slice arch.block.Block) × (Slice
    arch.block.Block) × (Slice list.bitslice.Planes))
  := do
  let i := Slice.len sums
  if i = 1#usize
  then
    let outputs1 ← list.prover.Summand.multiply self corners outputs
    let (p, index_mut_back) ← Slice.index_mut_usize sums 0#usize
    let (tables1, p1) ←
      list.bitslice.Combination.accumulate weights tables outputs1 p
    let sums1 := index_mut_back p1
    ok (tables1, outputs1, spare, sums1)
  else
    let i1 := Slice.len corners
    let half ← i1 / 2#usize
    let i2 := Slice.len sums
    let third ← i2 / 3#usize
    let at_zero ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice arch.block.Block) corners
        { «end» := half }
    let at_one ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice arch.block.Block)
        corners { start := half }
    let ((at_infinity, spare1), split_at_mut_back) ←
      core.slice.Slice.split_at_mut spare half
    let at_infinity1 ← list.prover.slopes at_zero at_one at_infinity
    let i3 ← 2#usize * third
    let i4 ← 2#usize * third
    let i5 ← 3#usize * third
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice list.bitslice.Planes) sums
        { start := 0#usize, «end» := third }
    let (tables1, outputs1, spare2, s1) ←
      list.prover.Summand.products self weights tables outputs at_zero spare1 s
    let sums1 := index_mut_back s1
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice list.bitslice.Planes) sums1
        { start := third, «end» := i3 }
    let (tables2, outputs2, spare3, s3) ←
      list.prover.Summand.products self weights tables1 outputs1 at_one spare2
        s2
    let sums2 := index_mut_back1 s3
    let (s4, index_mut_back2) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice list.bitslice.Planes) sums2
        { start := i4, «end» := i5 }
    let (tables3, outputs3, spare4, s5) ←
      list.prover.Summand.products self weights tables2 outputs2 at_infinity1
        spare3 s4
    let spare5 := split_at_mut_back (at_infinity1, spare4)
    let sums3 := index_mut_back2 s5
    ok (tables3, outputs3, spare5, sums3)
partial_fixpoint

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop0_loop0.body
  (v : alloc.vec.Vec Std.Usize) (trace : list.trace.Trace) (chunk : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (corners : alloc.vec.Vec arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.block.Block)) (alloc.vec.Vec arch.block.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done corners)
  | some block =>
    let i ← chunk * list.rows.CHUNK_BLOCKS
    let i1 ← i + block
    let s := alloc.vec.Vec.deref v
    let corners1 ← list.trace.Trace.read trace i1 s corners
    ok (cont (iter1, corners1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (trace : list.trace.Trace) (corners : alloc.vec.Vec arch.block.Block)
  (chunk : Std.Usize) :
  Result (alloc.vec.Vec arch.block.Block)
  := do
  loop
    (fun (iter1, corners1) => list.prover.Summand.on_grid_loop0_loop0.body v
      trace chunk iter1 corners1)
    (iter, corners)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop0_loop1.body
  (v : alloc.vec.Vec arch.poly.Gf128)
  (eq_chunk : alloc.vec.Vec arch.poly.Gf128) (chunk : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) v i
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq_chunk chunk
    let g2 ← arch.poly.Gf128.mul g g1
    let weights1 ← alloc.vec.Vec.push weights g2
    ok (cont (iter1, weights1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec arch.poly.Gf128)
  (eq_chunk : alloc.vec.Vec arch.poly.Gf128) (chunk : Std.Usize)
  (weights : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, weights1) => list.prover.Summand.on_grid_loop0_loop1.body v
      eq_chunk chunk iter1 weights1)
    (iter, weights)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop0.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v2 : alloc.vec.Vec arch.poly.Gf128)
  (v3 : alloc.vec.Vec (Array arch.poly.Gf128 512#usize))
  (trace : list.trace.Trace) (eq_chunk : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec list.bitslice.Planes)
  (corners : alloc.vec.Vec arch.block.Block)
  (spare : alloc.vec.Vec arch.block.Block) (tables : list.bitslice.Tables)
  (outputs : alloc.vec.Vec arch.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.bitslice.Planes) × (alloc.vec.Vec arch.block.Block) × (alloc.vec.Vec
    arch.block.Block) × list.bitslice.Tables × (alloc.vec.Vec
    arch.block.Block)) (alloc.vec.Vec list.bitslice.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some chunk =>
    let corners1 ← alloc.vec.Vec.clear Global corners
    let corners2 ←
      list.prover.Summand.on_grid_loop0_loop0
        { start := 0#usize, «end» := list.rows.CHUNK_BLOCKS } v trace corners1
        chunk
    let i := alloc.vec.Vec.len v2
    let weights := alloc.vec.Vec.with_capacity arch.poly.Gf128 i
    let i1 := alloc.vec.Vec.len v2
    let weights1 ←
      list.prover.Summand.on_grid_loop0_loop1 { start := 0#usize, «end» := i1 }
        v2 eq_chunk chunk weights
    let s := alloc.vec.Vec.deref weights1
    let weights2 ← list.bitslice.Combination.new s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut outputs)
    let s2 := alloc.vec.Vec.deref corners2
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut spare)
    let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sums)
    let (tables1, s5, s6, s7) ←
      list.prover.Summand.products
        { operands := v, gate_operands := v1, gate_weights := v2, linear := v3
        } weights2 tables s1 s2 s3 s4
    let sums1 := deref_mut_back2 s7
    let spare1 := deref_mut_back1 s6
    let outputs1 := deref_mut_back s5
    ok (cont (iter1, sums1, corners2, spare1, tables1, outputs1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (v2 : alloc.vec.Vec arch.poly.Gf128)
  (v3 : alloc.vec.Vec (Array arch.poly.Gf128 512#usize))
  (trace : list.trace.Trace) (eq_chunk : alloc.vec.Vec arch.poly.Gf128)
  (sums : alloc.vec.Vec list.bitslice.Planes)
  (corners : alloc.vec.Vec arch.block.Block)
  (spare : alloc.vec.Vec arch.block.Block) (tables : list.bitslice.Tables)
  (outputs : alloc.vec.Vec arch.block.Block) :
  Result (alloc.vec.Vec list.bitslice.Planes)
  := do
  loop
    (fun (iter1, sums1, corners1, spare1, tables1, outputs1) =>
      list.prover.Summand.on_grid_loop0.body v v1 v2 v3 trace eq_chunk iter1
      sums1 corners1 spare1 tables1 outputs1)
    (iter, sums, corners, spare, tables, outputs)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop body 3:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop1.body
  (eq_row : alloc.vec.Vec arch.poly.Gf128)
  (sums : alloc.vec.Vec list.bitslice.Planes)
  (iter : core.ops.range.Range Std.Usize)
  (grid : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done grid)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.bitslice.Planes) sums i
    let a ← list.bitslice.Planes.into_elements p
    let s ← lift (Array.to_slice a)
    let s1 := alloc.vec.Vec.deref eq_row
    let g ← field.gf128.dot s s1
    let grid1 ← alloc.vec.Vec.push grid g
    ok (cont (iter1, grid1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop 3:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop1
  (iter : core.ops.range.Range Std.Usize)
  (eq_row : alloc.vec.Vec arch.poly.Gf128)
  (sums : alloc.vec.Vec list.bitslice.Planes)
  (grid : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, grid1) => list.prover.Summand.on_grid_loop1.body eq_row sums
      iter1 grid1)
    (iter, grid)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop body 4:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop2.body
  (v : alloc.vec.Vec (Array arch.poly.Gf128 512#usize))
  (eq_row : alloc.vec.Vec arch.poly.Gf128)
  (eq_chunk : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (grid : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done grid)
  | some block =>
    let i ← block % list.rows.CHUNK_BLOCKS
    let index ← list.prover.grid_index i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        arch.poly.Gf128 512#usize)) v block
    let s ← lift (Array.to_slice a)
    let s1 := alloc.vec.Vec.deref eq_row
    let term ← field.gf128.dot s s1
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) grid index
    let i1 ← block / list.rows.CHUNK_BLOCKS
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) eq_chunk i1
    let g2 ← arch.poly.Gf128.mul g1 term
    let g3 ← arch.poly.Gf128.add g g2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        arch.poly.Gf128) grid index
    let grid1 := index_mut_back g3
    ok (cont (iter1, grid1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]: loop 4:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.on_grid_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array arch.poly.Gf128 512#usize))
  (eq_row : alloc.vec.Vec arch.poly.Gf128)
  (eq_chunk : alloc.vec.Vec arch.poly.Gf128)
  (grid : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, grid1) => list.prover.Summand.on_grid_loop2.body v eq_row
      eq_chunk iter1 grid1)
    (iter, grid)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::on_grid]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.Summand.on_grid
  (self : list.prover.Summand) (trace : list.trace.Trace)
  (point : Slice arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      arch.poly.Gf128) point
      { start := list.rows.CHUNK_VARIABLES, «end» := list.rows.MIN_LOG_ROWS }
  let eq_row ← list.multilinear.eq_table s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice arch.poly.Gf128) point
      { start := list.rows.MIN_LOG_ROWS }
  let eq_chunk ← list.multilinear.eq_table s1
  let p ← list.bitslice.Planes.zero
  let sums ←
    alloc.vec.from_elem list.bitslice.Planes.Insts.CoreCloneClone p
      list.prover.GRID
  let b ← arch.block.Block.splat 0#u64
  let i := alloc.vec.Vec.len self.operands
  let i1 ← list.rows.CHUNK_BLOCKS * i
  let spare ← alloc.vec.from_elem arch.block.Block.Insts.CoreCloneClone b i1
  let tables ← list.bitslice.Tables.new
  let b1 ← arch.block.Block.splat 0#u64
  let i2 := alloc.vec.Vec.len self.gate_weights
  let outputs ← alloc.vec.from_elem arch.block.Block.Insts.CoreCloneClone b1 i2
  let i3 := alloc.vec.Vec.len eq_chunk
  let sums1 ←
    list.prover.Summand.on_grid_loop0 { start := 0#usize, «end» := i3 }
      self.operands self.gate_operands self.gate_weights self.linear trace
      eq_chunk sums (alloc.vec.Vec.new arch.block.Block) spare tables outputs
  let grid := alloc.vec.Vec.with_capacity arch.poly.Gf128 list.prover.GRID
  let grid1 ←
    list.prover.Summand.on_grid_loop1
      { start := 0#usize, «end» := list.prover.GRID } eq_row sums1 grid
  let i4 := alloc.vec.Vec.len self.linear
  list.prover.Summand.on_grid_loop2 { start := 0#usize, «end» := i4 }
    self.linear eq_row eq_chunk grid1

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::new]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.new_loop0.body
  (v : alloc.vec.Vec list.circuit.Node) (ands : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (used : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done used)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) ands
        i
    let i2 ← lift (UScalar.cast .Usize i1)
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v i2
    let i3 ← lift (UScalar.cast .Usize node.left)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) used
        i3
    let used1 := index_mut_back true
    let i4 ← lift (UScalar.cast .Usize node.right)
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        used1 i4
    let used2 := index_mut_back1 true
    ok (cont (iter1, used2))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::new]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.new_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (ands : alloc.vec.Vec Std.U32) (used : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, used1) => list.prover.Summand.new_loop0.body v ands iter1
      used1)
    (iter, used)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::new]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.new_loop1.body
  (trace : list.trace.Trace) (used : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (operands : alloc.vec.Vec Std.Usize)
  (position : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (operands, position))
  | some wire =>
    let i := alloc.vec.Vec.len operands
    let position1 ← alloc.vec.Vec.push position i
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) used
        wire
    if b
    then
      let i1 ← lift (UScalar.cast .U32 wire)
      let i2 ← list.trace.Trace.column trace i1
      let operands1 ← alloc.vec.Vec.push operands i2
      ok (cont (iter1, operands1, position1))
    else ok (cont (iter1, operands, position1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::new]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.new_loop1
  (iter : core.ops.range.Range Std.Usize) (trace : list.trace.Trace)
  (used : alloc.vec.Vec Bool) (operands : alloc.vec.Vec Std.Usize)
  (position : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, operands1, position1) => list.prover.Summand.new_loop1.body
      trace used iter1 operands1 position1)
    (iter, operands, position)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::new]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.Summand.new_loop2.body
  (v : alloc.vec.Vec list.circuit.Node) (ands : alloc.vec.Vec Std.U32)
  (position : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (gate_operands : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gate_operands)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) ands
        i
    let i2 ← lift (UScalar.cast .Usize i1)
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        list.circuit.Node) v i2
    let i3 ← lift (UScalar.cast .Usize node.left)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        position i3
    let i5 ← lift (UScalar.cast .Usize node.right)
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        position i5
    let gate_operands1 ←
      alloc.vec.Vec.push gate_operands (Array.make 2#usize [ i4, i6 ] : Array
        Std.Usize 2#usize)
    ok (cont (iter1, gate_operands1))

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::new]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.Summand.new_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (ands : alloc.vec.Vec Std.U32) (position : alloc.vec.Vec Std.Usize)
  (gate_operands : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, gate_operands1) => list.prover.Summand.new_loop2.body v ands
      position iter1 gate_operands1)
    (iter, gate_operands)

/-- [rotatable_vrf::list::prover::{rotatable_vrf::list::prover::Summand}::new]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.Summand.new
  (circuit : list.circuit.Circuit) (depth : Std.Usize)
  (trace : list.trace.Trace) (gate_weights : alloc.vec.Vec arch.poly.Gf128)
  (linear : alloc.vec.Vec (Array arch.poly.Gf128 512#usize)) :
  Result list.prover.Summand
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      list.circuit.Layer) circuit.layers depth
  let i := alloc.vec.Vec.len circuit.nodes
  let used ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := alloc.vec.Vec.len l.ands
  let used1 ←
    list.prover.Summand.new_loop0 { start := 0#usize, «end» := i1 }
      circuit.nodes l.ands used
  let i2 := alloc.vec.Vec.len used1
  let position := alloc.vec.Vec.with_capacity Std.Usize i2
  let i3 := alloc.vec.Vec.len used1
  let (operands, position1) ←
    list.prover.Summand.new_loop1 { start := 0#usize, «end» := i3 } trace used1
      (alloc.vec.Vec.new Std.Usize) position
  let i4 := alloc.vec.Vec.len l.ands
  let gate_operands := alloc.vec.Vec.with_capacity (Array Std.Usize 2#usize) i4
  let i5 := alloc.vec.Vec.len l.ands
  let gate_operands1 ←
    list.prover.Summand.new_loop2 { start := 0#usize, «end» := i5 }
      circuit.nodes l.ands position1 gate_operands
  ok { operands, gate_operands := gate_operands1, gate_weights, linear }

/-- [rotatable_vrf::list::prover::linear_part]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.linear_part_loop0.body
  (v : alloc.vec.Vec list.circuit.Node) (trace : list.trace.Trace)
  (weights : Slice arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec Std.Usize)
  (column_weights : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec arch.poly.Gf128)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec arch.poly.Gf128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (columns, column_weights))
  | some wire =>
    let g ← Slice.index_usize weights wire
    let b ← field.gf128.Gf128.is_zero g
    if b
    then ok (cont (iter1, columns, column_weights))
    else
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          list.circuit.Node) v wire
      if n.kind != list.circuit.KEY
      then
        let i ← lift (UScalar.cast .U32 wire)
        let i1 ← list.trace.Trace.column trace i
        let columns1 ← alloc.vec.Vec.push columns i1
        let g1 ← Slice.index_usize weights wire
        let column_weights1 ← alloc.vec.Vec.push column_weights g1
        ok (cont (iter1, columns1, column_weights1))
      else ok (cont (iter1, columns, column_weights))

/-- [rotatable_vrf::list::prover::linear_part]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.linear_part_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (trace : list.trace.Trace) (weights : Slice arch.poly.Gf128)
  (columns : alloc.vec.Vec Std.Usize)
  (column_weights : alloc.vec.Vec arch.poly.Gf128) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec arch.poly.Gf128))
  := do
  loop
    (fun (iter1, columns1, column_weights1) =>
      list.prover.linear_part_loop0.body v trace weights iter1 columns1
      column_weights1)
    (iter, columns, column_weights)

/-- [rotatable_vrf::list::prover::linear_part]: loop body 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.linear_part_loop1_loop0.body
  (key_part : arch.poly.Gf128) (iter : core.ops.range.Range Std.Usize)
  (sums : Array arch.poly.Gf128 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    arch.poly.Gf128 512#usize)) (Array arch.poly.Gf128 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let g ← Array.index_usize sums i
    let g1 ← arch.poly.Gf128.add g key_part
    let a ← Array.update sums i g1
    ok (cont (iter1, a))

/-- [rotatable_vrf::list::prover::linear_part]: loop 2:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.linear_part_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (key_part : arch.poly.Gf128)
  (sums : Array arch.poly.Gf128 512#usize) :
  Result (Array arch.poly.Gf128 512#usize)
  := do
  loop
    (fun (iter1, sums1) => list.prover.linear_part_loop1_loop0.body key_part
      iter1 sums1)
    (iter, sums)

/-- [rotatable_vrf::list::prover::linear_part]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.linear_part_loop1.body
  (trace : list.trace.Trace) (key_part : arch.poly.Gf128)
  (columns : alloc.vec.Vec Std.Usize) (combination : list.bitslice.Combination)
  (iter : core.ops.range.Range Std.Usize) (tables : list.bitslice.Tables)
  (values : alloc.vec.Vec arch.block.Block)
  (linear : alloc.vec.Vec (Array arch.poly.Gf128 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.bitslice.Tables
    × (alloc.vec.Vec arch.block.Block) × (alloc.vec.Vec (Array arch.poly.Gf128
    512#usize))) (alloc.vec.Vec (Array arch.poly.Gf128 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done linear)
  | some block =>
    let values1 ← alloc.vec.Vec.clear Global values
    let s := alloc.vec.Vec.deref columns
    let values2 ← list.trace.Trace.read trace block s values1
    let s1 := alloc.vec.Vec.deref values2
    let (sums, tables1) ←
      list.bitslice.Combination.evaluate combination tables s1
    let sums1 ←
      list.prover.linear_part_loop1_loop0
        { start := 0#usize, «end» := list.bitslice.BLOCK_ROWS } key_part sums
    let linear1 ← alloc.vec.Vec.push linear sums1
    ok (cont (iter1, tables1, values2, linear1))

/-- [rotatable_vrf::list::prover::linear_part]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.linear_part_loop1
  (iter : core.ops.range.Range Std.Usize) (trace : list.trace.Trace)
  (key_part : arch.poly.Gf128) (columns : alloc.vec.Vec Std.Usize)
  (combination : list.bitslice.Combination) (tables : list.bitslice.Tables)
  (values : alloc.vec.Vec arch.block.Block)
  (linear : alloc.vec.Vec (Array arch.poly.Gf128 512#usize)) :
  Result (alloc.vec.Vec (Array arch.poly.Gf128 512#usize))
  := do
  loop
    (fun (iter1, tables1, values1, linear1) =>
      list.prover.linear_part_loop1.body trace key_part columns combination
      iter1 tables1 values1 linear1)
    (iter, tables, values, linear)

/-- [rotatable_vrf::list::prover::linear_part]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.linear_part
  (circuit : list.circuit.Circuit) (trace : list.trace.Trace)
  (blocks : Std.Usize) (weights : Slice arch.poly.Gf128)
  (key_part : arch.poly.Gf128) :
  Result (alloc.vec.Vec (Array arch.poly.Gf128 512#usize))
  := do
  let i := alloc.vec.Vec.len circuit.nodes
  let (columns, column_weights) ←
    list.prover.linear_part_loop0 { start := 0#usize, «end» := i }
      circuit.nodes trace weights (alloc.vec.Vec.new Std.Usize)
      (alloc.vec.Vec.new arch.poly.Gf128)
  let s := alloc.vec.Vec.deref column_weights
  let combination ← list.bitslice.Combination.new s
  let tables ← list.bitslice.Tables.new
  let i1 := alloc.vec.Vec.len columns
  let values := alloc.vec.Vec.with_capacity arch.block.Block i1
  let linear :=
    alloc.vec.Vec.with_capacity (Array arch.poly.Gf128 512#usize) blocks
  list.prover.linear_part_loop1 { start := 0#usize, «end» := blocks } trace
    key_part columns combination tables values linear

/-- [rotatable_vrf::list::prover::challenges]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.challenges_loop.body
  (iter : core.ops.range.Range Std.Usize) (verifier : vole.channel.Sender)
  (challenges : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × vole.channel.Sender ×
    (alloc.vec.Vec arch.poly.Gf128)) ((alloc.vec.Vec arch.poly.Gf128) ×
    vole.channel.Sender))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (challenges, verifier))
  | some _ =>
    let (g, verifier1) ← vole.channel.Sender.challenge verifier
    let challenges1 ← alloc.vec.Vec.push challenges g
    ok (cont (iter1, verifier1, challenges1))

/-- [rotatable_vrf::list::prover::challenges]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.challenges_loop
  (iter : core.ops.range.Range Std.Usize) (verifier : vole.channel.Sender)
  (challenges : alloc.vec.Vec arch.poly.Gf128) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × vole.channel.Sender)
  := do
  loop
    (fun (iter1, verifier1, challenges1) => list.prover.challenges_loop.body
      iter1 verifier1 challenges1)
    (iter, verifier, challenges)

/-- [rotatable_vrf::list::prover::challenges]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.challenges
  (verifier : vole.channel.Sender) (count : Std.Usize) :
  Result ((alloc.vec.Vec arch.poly.Gf128) × vole.channel.Sender)
  := do
  let challenges := alloc.vec.Vec.with_capacity arch.poly.Gf128 count
  list.prover.challenges_loop { start := 0#usize, «end» := count } verifier
    challenges

/-- [rotatable_vrf::list::prover::prove]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.prove_loop0.body
  (key : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (key_elements : alloc.vec.Vec arch.poly.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    arch.poly.Gf128)) (alloc.vec.Vec arch.poly.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key_elements)
  | some i =>
    let b ← bits.Bit.of key i
    let g ← field.gf128.Gf128.from_bit b
    let key_elements1 ← alloc.vec.Vec.push key_elements g
    ok (cont (iter1, key_elements1))

/-- [rotatable_vrf::list::prover::prove]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.prove_loop0
  (iter : core.ops.range.Range Std.Usize) (key : Slice Std.U64)
  (key_elements : alloc.vec.Vec arch.poly.Gf128) :
  Result (alloc.vec.Vec arch.poly.Gf128)
  := do
  loop
    (fun (iter1, key_elements1) => list.prover.prove_loop0.body key iter1
      key_elements1)
    (iter, key_elements)

/-- [rotatable_vrf::list::prover::prove]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.list.prover.prove_loop1.body
  (v : alloc.vec.Vec list.circuit.Node) (v1 : alloc.vec.Vec list.circuit.Layer)
  (i : Std.Usize) (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.U32)
  (trace : list.trace.Trace) (rows : list.rows.Rows)
  (key_elements : alloc.vec.Vec arch.poly.Gf128)
  (iter : core.ops.range.Range Std.Usize) (verifier : vole.channel.Sender)
  (v3 : alloc.vec.Vec arch.poly.Gf128) (g : arch.poly.Gf128)
  (weights : alloc.vec.Vec arch.poly.Gf128) (folded : list.prover.Folded) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × vole.channel.Sender ×
    (alloc.vec.Vec arch.poly.Gf128) × arch.poly.Gf128 × (alloc.vec.Vec
    arch.poly.Gf128) × list.prover.Folded) vole.channel.Sender)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done verifier)
  | some i2 =>
    let i3 := alloc.vec.Vec.len v1
    let depth ← i3 - i2
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weights)
    let (gate_weights, s1) ←
      list.weights.take_layer
        {
          nodes := v,
          layers := v1,
          row_bits := i,
          key_bits := i1,
          outputs := v2
        } depth s
    let weights1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref weights1
    let s3 := alloc.vec.Vec.deref key_elements
    let key_part ←
      list.weights.key_part arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing
        {
          nodes := v,
          layers := v1,
          row_bits := i,
          key_bits := i1,
          outputs := v2
        } s2 s3
    let i4 ← list.rows.Rows.blocks rows
    let s4 := alloc.vec.Vec.deref weights1
    let linear ←
      list.prover.linear_part
        {
          nodes := v,
          layers := v1,
          row_bits := i,
          key_bits := i1,
          outputs := v2
        } trace i4 s4 key_part
    let summand ←
      list.prover.Summand.new
        {
          nodes := v,
          layers := v1,
          row_bits := i,
          key_bits := i1,
          outputs := v2
        } depth trace gate_weights linear
    let s5 := alloc.vec.Vec.deref v3
    let grid ← list.prover.Summand.on_grid summand trace s5
    let (claim, verifier1) ←
      list.prover.grid_rounds grid { point := v3, value := g } verifier
    let s6 := alloc.vec.Vec.deref claim.point
    let folded1 ← list.prover.Summand.fold_chunks summand trace s6 folded
    let (folded2, claim1, verifier2) ←
      list.prover.field_rounds summand folded1 claim verifier1
    let (left, right) ← list.prover.Summand.factors summand folded2
    let s7 := alloc.vec.Vec.deref left
    let s8 := alloc.vec.Vec.deref right
    let product ← field.gf128.dot s7 s8
    let (_, verifier3) ← vole.channel.Sender.send_one verifier2 product
    let ((gate_point, a, b), verifier4) ←
      list.prover.inner_product_rounds left right verifier3
    let (lambda, verifier5) ← vole.channel.Sender.send_two verifier4 a b
    let (mu, verifier6) ← vole.channel.Sender.challenge verifier5
    let g1 ← arch.poly.Gf128.mul lambda a
    let g2 ← arch.poly.Gf128.add product g1
    let g3 ← arch.poly.Gf128.mul mu b
    let sum ← arch.poly.Gf128.add g2 g3
    let g4 ← arch.poly.Gf128.add claim1.value sum
    let (s9, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut weights1)
    let s10 := alloc.vec.Vec.deref summand.gate_weights
    let s11 := alloc.vec.Vec.deref gate_point
    let s12 ←
      list.weights.add_operands
        {
          nodes := v,
          layers := v1,
          row_bits := i,
          key_bits := i1,
          outputs := v2
        } depth s9 s10 s11 lambda mu
    let weights2 := deref_mut_back1 s12
    ok (cont (iter1, verifier6, claim1.point, g4, weights2, folded2))

/-- [rotatable_vrf::list::prover::prove]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.list.prover.prove_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.circuit.Node)
  (v1 : alloc.vec.Vec list.circuit.Layer) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.U32) (trace : list.trace.Trace)
  (rows : list.rows.Rows) (verifier : vole.channel.Sender)
  (key_elements : alloc.vec.Vec arch.poly.Gf128)
  (v3 : alloc.vec.Vec arch.poly.Gf128) (g : arch.poly.Gf128)
  (weights : alloc.vec.Vec arch.poly.Gf128) (folded : list.prover.Folded) :
  Result vole.channel.Sender
  := do
  loop
    (fun (iter1, verifier1, v4, g1, weights1, folded1) =>
      list.prover.prove_loop1.body v v1 i i1 v2 trace rows key_elements iter1
      verifier1 v4 g1 weights1 folded1)
    (iter, verifier, v3, g, weights, folded)

/-- [rotatable_vrf::list::prover::prove]:
    Source: 'designs/d-sys-transparency/rust/src/list/prover.rs' -/
def _root_.rotatable_vrf.list.prover.prove
  (circuit : list.circuit.Circuit) (trace : list.trace.Trace)
  (rows : list.rows.Rows) (key : Slice Std.U64)
  (verifier : vole.channel.Sender) :
  Result (list.trace.Trace × vole.channel.Sender)
  := do
  let trace1 ← list.trace.Trace.evaluate trace rows key circuit.key_bits
  let key_elements :=
    alloc.vec.Vec.with_capacity arch.poly.Gf128 circuit.key_bits
  let key_elements1 ←
    list.prover.prove_loop0 { start := 0#usize, «end» := circuit.key_bits } key
      key_elements
  let i ← list.rows.Rows.impl.log_len rows
  let (v, verifier1) ← list.prover.challenges verifier i
  let g ← field.gf128.Gf128.zero
  let i1 := alloc.vec.Vec.len circuit.outputs
  let (v1, verifier2) ← list.prover.challenges verifier1 i1
  let s := alloc.vec.Vec.deref v1
  let weights ← list.weights.on_outputs circuit s
  let i2 := alloc.vec.Vec.len circuit.layers
  let verifier3 ←
    list.prover.prove_loop1 { start := 1#usize, «end» := i2 } circuit.nodes
      circuit.layers circuit.row_bits circuit.key_bits circuit.outputs trace1
      rows verifier2 key_elements1 v g weights
      {
        operands := (alloc.vec.Vec.new (alloc.vec.Vec arch.poly.Gf128)),
        linear := (alloc.vec.Vec.new arch.poly.Gf128)
      }
  ok (trace1, verifier3)

end rotatable_vrf
