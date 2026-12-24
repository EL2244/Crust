-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Keys
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.RingField
import VrfRust.LatticeVrf.Models.Cache
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]
variable [D : Cache]

/-- [lattice_vrf::expand::stretch::HINT_BUCKETS]
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.expand.stretch.HINT_BUCKETS : Std.Usize := 32#usize

/-- [lattice_vrf::expand::stretch::with_hint]:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
def _root_.lattice_vrf.expand.stretch.with_hint
  (u : Std.I32) (width_bits : Std.U32) (hint : Std.I32) : Result Std.I32 := do
  let width ← 1#i32 <<< width_bits
  let i ← width - 1#i32
  let i1 ← lift (u &&& i)
  let i2 ← width / 2#i32
  if i1 < i2
  then let i3 ← u >>> width_bits
       i3 - hint
  else let i3 ← u >>> width_bits
       i3 + hint

/-- [lattice_vrf::expand::stretch::bucket]:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
def _root_.lattice_vrf.expand.stretch.bucket
  (u : Std.I32) (width_bits : Std.U32) (hint_step : Std.I32) :
  Result Std.Usize
  := do
  let i ← 1#i32 <<< width_bits
  let last ← i - 1#i32
  let below ← lift (u &&& last)
  let above ← last - below
  let distance ← if below < above
                 then ok below
                 else ok above
  let i1 ← distance / hint_step
  ok (IScalar.hcast .Usize i1)

/-- [lattice_vrf::expand::stretch::stretch_layer]: loop body 1:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.stretch.stretch_layer_loop0_loop0.body
  (i : Std.U32) (rank : Std.Usize)
  (phase : alloc.vec.Vec (Array Std.I64 256#usize))
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) (found : Std.U32)
  (scale : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (u : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some k =>
    let i1 ← k / ring.DEGREE
    let n ← k % ring.DEGREE
    let i2 ← lift (UScalar.cast .Usize found)
    let i3 ← i2 * rank
    let i4 ← i3 + i1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) phase i4
    let i5 ← Array.index_usize a n
    let phi ← ring.centre i5
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) y i1
    let i6 ← Array.index_usize a1 n
    let i7 ← lift (IScalar.cast .I64 i6)
    let i8 ← i7 * scale
    let i9 ← phi - i8
    let i10 ← 1#i64 <<< i
    let i11 ← i10 - 1#i64
    let i12 ← lift (i9 &&& i11)
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) u i1
    let i13 ← lift (IScalar.cast .I32 i12)
    let a3 ← Array.update a2 n i13
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [lattice_vrf::expand::stretch::stretch_layer]: loop 1:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.stretch.stretch_layer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (rank : Std.Usize)
  (phase : alloc.vec.Vec (Array Std.I64 256#usize))
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) (found : Std.U32)
  (scale : Std.I64) (u : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, u1) => expand.stretch.stretch_layer_loop0_loop0.body i rank
      phase y found scale iter1 u1)
    (iter, u)

/-- [lattice_vrf::expand::stretch::stretch_layer]: loop body 2:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.stretch.stretch_layer_loop0_loop1.body
  (i : Std.U32) (rounded : alloc.vec.Vec (Array Std.I32 256#usize))
  (place : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some k =>
    let i1 ← k / ring.DEGREE
    let n ← k % ring.DEGREE
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) rounded i1
    let i2 ← Array.index_usize a n
    let i3 ← 1#i32 <<< i
    let i4 ← i3 - 1#i32
    let i5 ← lift (i2 &&& i4)
    let i6 ← i5 * place
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) y i1
    let i7 ← Array.index_usize a1 n
    let i8 ← i7 + i6
    let a2 ← Array.update a1 n i8
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [lattice_vrf::expand::stretch::stretch_layer]: loop 2:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.stretch.stretch_layer_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (rounded : alloc.vec.Vec (Array Std.I32 256#usize)) (place : Std.I32) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, y1) => expand.stretch.stretch_layer_loop0_loop1.body i rounded
      place iter1 y1)
    (iter, y)

/-- [lattice_vrf::expand::stretch::stretch_layer]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.stretch.stretch_layer_loop0.body
  {C : Type} (CutInst : expand.stretch.Cut C) (i : Std.Usize) (i1 : Std.U32)
  (i2 : Std.U32) (i3 : Std.U32) (i4 : Std.I32) (i5 : Std.I32)
  (rank : Std.Usize) (phase : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.U32) (form : C)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × C × (alloc.vec.Vec
    (Array Std.I32 256#usize))) (C × (alloc.vec.Vec (Array Std.I32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (form, y))
  | some found =>
    let i6 ← found + 1#u32
    let i7 ← i6 * i2
    let i8 ← i1 - i7
    let scale ← 1#i64 <<< i8
    let a := Array.repeat 256#usize 0#i32
    let u ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
        a rank
    let i9 ← rank * ring.DEGREE
    let u1 ←
      expand.stretch.stretch_layer_loop0_loop0
        { start := 0#usize, «end» := i9 } i1 rank phase y found scale u
    let i10 ← lift (UScalar.cast .Usize found)
    let i11 ← i1 - i2
    let s := alloc.vec.Vec.deref u1
    let (rounded, form1) ←
      CutInst.cut form
        {
          number := i,
          modulus_bits := i1,
          base_bits := i2,
          digits := i3,
          mask_factor := i4,
          hint_step := i5
        } i10 i11 s
    let i12 ← found * i2
    let place ← 1#i32 <<< i12
    let i13 ← rank * ring.DEGREE
    let y1 ←
      expand.stretch.stretch_layer_loop0_loop1
        { start := 0#usize, «end» := i13 } i2 y rounded place
    ok (cont (iter1, form1, y1))

/-- [lattice_vrf::expand::stretch::stretch_layer]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.stretch.stretch_layer_loop0
  {C : Type} (CutInst : expand.stretch.Cut C)
  (iter : core.ops.range.Range Std.U32) (i : Std.Usize) (i1 : Std.U32)
  (i2 : Std.U32) (i3 : Std.U32) (i4 : Std.I32) (i5 : Std.I32) (form : C)
  (rank : Std.Usize) (phase : alloc.vec.Vec (Array Std.I64 256#usize))
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (C × (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, form1, y1) => expand.stretch.stretch_layer_loop0.body CutInst
      i i1 i2 i3 i4 i5 rank phase iter1 form1 y1)
    (iter, form, y)

/-- [lattice_vrf::expand::stretch::stretch_layer]: loop body 3:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.stretch.stretch_layer_loop1.body
  (width_bits : Std.U32) (rounded : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some k =>
    let i ← k / ring.DEGREE
    let n ← k % ring.DEGREE
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) rounded i
    let i1 ← Array.index_usize a n
    let i2 ← 1#i32 <<< width_bits
    let i3 ← i1 * i2
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) y i
    let i4 ← Array.index_usize a1 n
    let i5 ← i4 - i3
    let a2 ← Array.update a1 n i5
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [lattice_vrf::expand::stretch::stretch_layer]: loop 3:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.stretch.stretch_layer_loop1
  (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) (width_bits : Std.U32)
  (rounded : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, y1) => expand.stretch.stretch_layer_loop1.body width_bits
      rounded iter1 y1)
    (iter, y)

/-- [lattice_vrf::expand::stretch::stretch_layer]:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
def _root_.lattice_vrf.expand.stretch.stretch_layer
  {C : Type} (CutInst : expand.stretch.Cut C) (key : keys.PublicKey)
  (layer : params.StretchLayer) (c : Array Std.I32 256#usize)
  (z : Slice (Array Std.I32 256#usize)) (form : C) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × C)
  := do
  let rank ← Array.index_usize params.RANKS layer.number
  let i ← layer.number - 1#usize
  let phase ← keys.PublicKey.phase key i c z
  let a := Array.repeat 256#usize 0#i32
  let y ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      rank
  let (form1, y1) ←
    expand.stretch.stretch_layer_loop0 CutInst
      { start := 0#u32, «end» := layer.digits } layer.number layer.modulus_bits
      layer.base_bits layer.digits layer.mask_factor layer.hint_step form rank
      phase y
  let width_bits ← layer.digits * layer.base_bits
  let i1 ← lift (UScalar.cast .Usize layer.digits)
  let s := alloc.vec.Vec.deref y1
  let (rounded, form2) ← CutInst.cut form1 layer i1 width_bits s
  let i2 ← rank * ring.DEGREE
  let y2 ←
    expand.stretch.stretch_layer_loop1 { start := 0#usize, «end» := i2 } y1
      width_bits rounded
  ok (y2, form2)

/-- [lattice_vrf::expand::stretch::stretch]:
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
def _root_.lattice_vrf.expand.stretch.stretch
  {C : Type} (CutInst : expand.stretch.Cut C) (key : keys.PublicKey)
  (response : expand.Response) (form : C) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × C)
  := do
  let sl ← Array.index_usize params.STRETCH_LAYERS 0#usize
  let s := alloc.vec.Vec.deref response.z
  let (z, form1) ←
    expand.stretch.stretch_layer CutInst key sl response.c s form
  let sl1 ← Array.index_usize params.STRETCH_LAYERS 1#usize
  let s1 := alloc.vec.Vec.deref z
  expand.stretch.stretch_layer CutInst key sl1 response.c s1 form1

end lattice_vrf
