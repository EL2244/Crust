-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Ct
import VrfRust.LatticeVrf.Funs.Keys
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.Ring
import VrfRust.LatticeVrf.Models.Cache
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]
variable [D : Cache]

/-- [lattice_vrf::expand::fan::challenge_share]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.challenge_share_loop.body
  (c : Array Std.I32 256#usize) (j : Std.Usize) (stride : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (share : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share)
  | some n =>
    let i ← n * stride
    let i1 ← j + i
    let i2 ← Array.index_usize c i1
    let i3 ← n * stride
    let a ← Array.update share i3 i2
    ok (cont (iter1, a))

/-- [lattice_vrf::expand::fan::challenge_share]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.challenge_share_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I32 256#usize)
  (j : Std.Usize) (stride : Std.Usize) (share : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, share1) => expand.fan.challenge_share_loop.body c j stride
      iter1 share1)
    (iter, share)

/-- [lattice_vrf::expand::fan::challenge_share]:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
def _root_.lattice_vrf.expand.fan.challenge_share
  (c : Array Std.I32 256#usize) (j : Std.Usize) (stride : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  let share := Array.repeat 256#usize 0#i32
  let i ← ring.DEGREE / stride
  expand.fan.challenge_share_loop { start := 0#usize, «end» := i } c j stride
    share

/-- [lattice_vrf::expand::fan::guard_band]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.guard_band_loop.body
  (c : Array Std.I32 256#usize) (j : Std.Usize) (stride : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some n =>
    let i ← n * stride
    let i1 ← j + i
    let i2 ← Array.index_usize c i1
    let i3 ← lift (i2 &&& 1#i32)
    let count1 ← count + i3
    ok (cont (iter1, count1))

/-- [lattice_vrf::expand::fan::guard_band]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.guard_band_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I32 256#usize)
  (j : Std.Usize) (stride : Std.Usize) (count : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, count1) => expand.fan.guard_band_loop.body c j stride iter1
      count1)
    (iter, count)

/-- [lattice_vrf::expand::fan::guard_band]:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
def _root_.lattice_vrf.expand.fan.guard_band
  (c : Array Std.I32 256#usize) (j : Std.Usize) (stride : Std.Usize) :
  Result Std.I32
  := do
  let i ← ring.DEGREE / stride
  expand.fan.guard_band_loop { start := 0#usize, «end» := i } c j stride 0#i32

/-- [lattice_vrf::expand::fan::round::SCALE]
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.expand.fan.round.SCALE : Std.I32 := 33554432#i32

/-- [lattice_vrf::expand::fan::round]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.round_loop0.body
  (phase : Array Std.I64 256#usize) (band : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (guard : ct.RangeChecks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks)
    ct.RangeChecks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done guard)
  | some n =>
    let i ← Array.index_usize phase n
    let i1 ← lift (IScalar.cast .I64 expand.fan.round.SCALE)
    let i2 ← i1 - 1#i64
    let i3 ← lift (i &&& i2)
    let i4 ← lift (IScalar.cast .I32 i3)
    let guard1 ←
      ct.RangeChecks.keeps_from_ends guard i4 band expand.fan.round.SCALE
    ok (cont (iter1, guard1))

/-- [lattice_vrf::expand::fan::round]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.round_loop0
  (iter : core.ops.range.Range Std.Usize) (phase : Array Std.I64 256#usize)
  (band : Std.I32) (guard : ct.RangeChecks) :
  Result ct.RangeChecks
  := do
  loop
    (fun (iter1, guard1) => expand.fan.round_loop0.body phase band iter1
      guard1)
    (iter, guard)

/-- [lattice_vrf::expand::fan::round]: loop body 1:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.round_loop1.body
  (phase : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (rounded : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rounded)
  | some n =>
    let i ← Array.index_usize phase n
    let i1 ← i >>> params.SCALE_BITS
    let i2 ← lift (IScalar.cast .I32 i1)
    let a ← Array.update rounded n i2
    ok (cont (iter1, a))

/-- [lattice_vrf::expand::fan::round]: loop 1:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.round_loop1
  (iter : core.ops.range.Range Std.Usize) (phase : Array Std.I64 256#usize)
  (rounded : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, rounded1) => expand.fan.round_loop1.body phase iter1 rounded1)
    (iter, rounded)

/-- [lattice_vrf::expand::fan::round]:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
def _root_.lattice_vrf.expand.fan.round
  (phase : Array Std.I64 256#usize) (band : Std.I32) (guard : ct.RangeChecks) :
  Result ((Array Std.I32 256#usize) × ct.RangeChecks)
  := do
  let guard1 ←
    expand.fan.round_loop0 { start := 0#usize, «end» := ring.DEGREE } phase
      band guard
  let rounded := Array.repeat 256#usize 0#i32
  let rounded1 ←
    expand.fan.round_loop1 { start := 0#usize, «end» := ring.DEGREE } phase
      rounded
  ok (rounded1, guard1)

/-- [lattice_vrf::expand::fan::gather]: loop body 1:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.gather_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (rounded : Slice (Array Std.I32 256#usize)) (d : Std.Usize)
  (rank : Std.Usize) (i3 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (element : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done element)
  | some a =>
    let i4 ← a * rank
    let i5 ← i4 + i3
    let a1 ← Slice.index_usize rounded i5
    let element1 ←
      expand.fan.FanLayer.copy_part { number := i, radix := i1, stride := i2 }
        a1 d element a
    ok (cont (iter1, element1))

/-- [lattice_vrf::expand::fan::gather]: loop 1:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.gather_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (rounded : Slice (Array Std.I32 256#usize)) (d : Std.Usize)
  (rank : Std.Usize) (i3 : Std.Usize) (element : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, element1) => expand.fan.gather_loop0_loop0.body i i1 i2
      rounded d rank i3 iter1 element1)
    (iter, element)

/-- [lattice_vrf::expand::fan::gather]: loop body 2:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.gather_loop0_loop1.body
  (band : Std.I32) (element : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (guard : ct.RangeChecks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks)
    ct.RangeChecks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done guard)
  | some n =>
    let i ← Array.index_usize element n
    let guard1 ←
      ct.RangeChecks.keeps_from_ends guard i band params.MAX_QUOTIENT
    ok (cont (iter1, guard1))

/-- [lattice_vrf::expand::fan::gather]: loop 2:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.gather_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (band : Std.I32)
  (guard : ct.RangeChecks) (element : Array Std.I32 256#usize) :
  Result ct.RangeChecks
  := do
  loop
    (fun (iter1, guard1) => expand.fan.gather_loop0_loop1.body band element
      iter1 guard1)
    (iter, guard)

/-- [lattice_vrf::expand::fan::gather]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.gather_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (rounded : Slice (Array Std.I32 256#usize)) (d : Std.Usize) (band : Std.I32)
  (rank : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (guard : ct.RangeChecks) (child : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks ×
    (alloc.vec.Vec (Array Std.I32 256#usize))) ((alloc.vec.Vec (Array Std.I32
    256#usize)) × ct.RangeChecks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (child, guard))
  | some i3 =>
    let element := Array.repeat 256#usize 0#i32
    let element1 ←
      expand.fan.gather_loop0_loop0 { start := 0#usize, «end» := i1 } i i1 i2
        rounded d rank i3 element
    let guard1 ←
      expand.fan.gather_loop0_loop1 { start := 0#usize, «end» := ring.DEGREE }
        band guard element1
    let child1 ← alloc.vec.Vec.push child element1
    ok (cont (iter1, guard1, child1))

/-- [lattice_vrf::expand::fan::gather]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.gather_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (rounded : Slice (Array Std.I32 256#usize)) (d : Std.Usize)
  (band : Std.I32) (guard : ct.RangeChecks) (rank : Std.Usize)
  (child : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × ct.RangeChecks)
  := do
  loop
    (fun (iter1, guard1, child1) => expand.fan.gather_loop0.body i i1 i2
      rounded d band rank iter1 guard1 child1)
    (iter, guard, child)

/-- [lattice_vrf::expand::fan::gather]:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
def _root_.lattice_vrf.expand.fan.gather
  (layer : params.FanLayer) (rounded : Slice (Array Std.I32 256#usize))
  (d : Std.Usize) (band : Std.I32) (guard : ct.RangeChecks) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × ct.RangeChecks)
  := do
  let rank ← Array.index_usize params.RANKS layer.number
  let child := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) rank
  expand.fan.gather_loop0 { start := 0#usize, «end» := rank } layer.number
    layer.radix layer.stride rounded d band guard rank child

/-- [lattice_vrf::expand::fan::round_all]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.round_all_loop.body
  (phase : Slice (Array Std.I64 256#usize)) (band : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (guard : ct.RangeChecks)
  (rounded : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks ×
    (alloc.vec.Vec (Array Std.I32 256#usize))) ((alloc.vec.Vec (Array Std.I32
    256#usize)) × ct.RangeChecks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rounded, guard))
  | some row =>
    let a ← Slice.index_usize phase row
    let (a1, guard1) ← expand.fan.round a band guard
    let rounded1 ← alloc.vec.Vec.push rounded a1
    ok (cont (iter1, guard1, rounded1))

/-- [lattice_vrf::expand::fan::round_all]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.round_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (phase : Slice (Array Std.I64 256#usize)) (band : Std.I32)
  (guard : ct.RangeChecks) (rounded : alloc.vec.Vec (Array Std.I32 256#usize))
  :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × ct.RangeChecks)
  := do
  loop
    (fun (iter1, guard1, rounded1) => expand.fan.round_all_loop.body phase band
      iter1 guard1 rounded1)
    (iter, guard, rounded)

/-- [lattice_vrf::expand::fan::round_all]:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
def _root_.lattice_vrf.expand.fan.round_all
  (phase : Slice (Array Std.I64 256#usize)) (band : Std.I32)
  (guard : ct.RangeChecks) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × ct.RangeChecks)
  := do
  let i := Slice.len phase
  let rounded := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i
  let i1 := Slice.len phase
  expand.fan.round_all_loop { start := 0#usize, «end» := i1 } phase band guard
    rounded

/-- [lattice_vrf::expand::fan::fan_layer]: loop body 1:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.fan_layer_loop0_loop0.body
  (i : Std.Usize) (radix : Std.Usize) (stride : Std.Usize)
  (c : Array Std.I32 256#usize) (j : Std.Usize)
  (rounded : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (guard : ct.RangeChecks)
  (children : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))) (ct.RangeChecks
    × (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (guard, children))
  | some d =>
    let i1 ← d * stride
    let i2 ← j + i1
    let i3 ← radix * stride
    let band ← expand.fan.guard_band c i2 i3
    let s := alloc.vec.Vec.deref rounded
    let (v, guard1) ←
      expand.fan.gather { number := i, radix, stride } s d band guard
    let i4 ← d * stride
    let i5 ← j + i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Array Std.I32 256#usize))) children i5
    let children1 := index_mut_back v
    ok (cont (iter1, guard1, children1))

/-- [lattice_vrf::expand::fan::fan_layer]: loop 1:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.fan_layer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (radix : Std.Usize)
  (stride : Std.Usize) (c : Array Std.I32 256#usize) (guard : ct.RangeChecks)
  (children : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (j : Std.Usize) (rounded : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ct.RangeChecks × (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32
    256#usize))))
  := do
  loop
    (fun (iter1, guard1, children1) => expand.fan.fan_layer_loop0_loop0.body i
      radix stride c j rounded iter1 guard1 children1)
    (iter, guard, children)

/-- [lattice_vrf::expand::fan::fan_layer]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.fan_layer_loop0.body
  (key : keys.PublicKey) (i : Std.Usize) (radix : Std.Usize)
  (stride : Std.Usize) (c : Array Std.I32 256#usize)
  (responses : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (iter : core.ops.range.Range Std.Usize) (guard : ct.RangeChecks)
  (children : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))) ((alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I32 256#usize))) × ct.RangeChecks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (children, guard))
  | some j =>
    let i1 ← i - 1#usize
    let a ← expand.fan.challenge_share c j stride
    let v ← Slice.index_usize responses j
    let s := alloc.vec.Vec.deref v
    let phase ← keys.PublicKey.phase key i1 a s
    let s1 := alloc.vec.Vec.deref phase
    let i2 ← expand.fan.guard_band c j stride
    let (rounded, guard1) ← expand.fan.round_all s1 i2 guard
    let (guard2, children1) ←
      expand.fan.fan_layer_loop0_loop0 { start := 0#usize, «end» := radix } i
        radix stride c guard1 children j rounded
    ok (cont (iter1, guard2, children1))

/-- [lattice_vrf::expand::fan::fan_layer]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.fan_layer_loop0
  (iter : core.ops.range.Range Std.Usize) (key : keys.PublicKey)
  (i : Std.Usize) (radix : Std.Usize) (stride : Std.Usize)
  (c : Array Std.I32 256#usize)
  (responses : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (guard : ct.RangeChecks)
  (children : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    ct.RangeChecks)
  := do
  loop
    (fun (iter1, guard1, children1) => expand.fan.fan_layer_loop0.body key i
      radix stride c responses iter1 guard1 children1)
    (iter, guard, children)

/-- [lattice_vrf::expand::fan::fan_layer]:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
def _root_.lattice_vrf.expand.fan.fan_layer
  (key : keys.PublicKey) (layer : params.FanLayer)
  (c : Array Std.I32 256#usize)
  (responses : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (guard : ct.RangeChecks) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    ct.RangeChecks)
  := do
  let i ← layer.radix * layer.stride
  let children ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec (core.clone.CloneArray
      256#usize core.clone.CloneI32)) (alloc.vec.Vec.new (Array Std.I32
      256#usize)) i
  expand.fan.fan_layer_loop0 { start := 0#usize, «end» := layer.stride } key
    layer.number layer.radix layer.stride c responses guard children

/-- [lattice_vrf::expand::fan::fan]: loop body 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.expand.fan.fan_loop.body
  (key : keys.PublicKey) (c : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (guard : ct.RangeChecks)
  (responses : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))) ((alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I32 256#usize))) × ct.RangeChecks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (responses, guard))
  | some i =>
    let fl ← Array.index_usize params.FAN_LAYERS i
    let s := alloc.vec.Vec.deref responses
    let (responses1, guard1) ← expand.fan.fan_layer key fl c s guard
    ok (cont (iter1, guard1, responses1))

/-- [lattice_vrf::expand::fan::fan]: loop 0:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
@[rust_loop]
def _root_.lattice_vrf.expand.fan.fan_loop
  (iter : core.ops.range.Range Std.Usize) (key : keys.PublicKey)
  (c : Array Std.I32 256#usize) (guard : ct.RangeChecks)
  (responses : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    ct.RangeChecks)
  := do
  loop
    (fun (iter1, guard1, responses1) => expand.fan.fan_loop.body key c iter1
      guard1 responses1)
    (iter, guard, responses)

/-- [lattice_vrf::expand::fan::fan]:
    Source: 'designs/d-lattice/rust/src/expand/fan.rs' -/
def _root_.lattice_vrf.expand.fan.fan
  (key : keys.PublicKey) (c : Array Std.I32 256#usize)
  (z : alloc.vec.Vec (Array Std.I32 256#usize)) (guard : ct.RangeChecks) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    ct.RangeChecks)
  := do
  let responses ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.I32
      256#usize))) z
  expand.fan.fan_loop { start := 0#usize, «end» := 4#usize } key c guard
    responses

end lattice_vrf
