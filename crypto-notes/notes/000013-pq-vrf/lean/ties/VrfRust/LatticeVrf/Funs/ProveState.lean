-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Expand
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.ProveGauss
import VrfRust.LatticeVrf.Funs.Ring
import VrfRust.LatticeVrf.Funs.Tables
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::prove::state::concatenate]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.concatenate
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let both ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI32) a
  alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
    core.clone.CloneI32) both b

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::movement]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.State.movement
  (secrets : keys.Secrets) : Result prove.state.State := do
  let c := Array.repeat 256#usize 0#i32
  let c1 ← Array.update c 0#usize 1#i32
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.I32 256#usize))) secrets.e 0#usize
  let s := alloc.vec.Vec.deref v
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.I32 256#usize))) secrets.s 1#usize
  let s1 := alloc.vec.Vec.deref v1
  let first ← prove.state.concatenate s s1
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.I32 256#usize))) secrets.e 1#usize
  let s2 := alloc.vec.Vec.deref v2
  let v3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.I32 256#usize))) secrets.s 2#usize
  let s3 := alloc.vec.Vec.deref v3
  let second ← prove.state.concatenate s2 s3
  let v4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.I32 256#usize))) secrets.s 0#usize
  let s4 := alloc.vec.Vec.deref v4
  let v5 ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI32) s4
  ok
    {
      response := { c := c1, z := v5 },
      masks := (Array.make 2#usize [ first, second ])
    }

/-- [lattice_vrf::prove::state::LAMBDA_1]
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.prove.state.LAMBDA_1 : Std.I64 := 26#i64

/-- [lattice_vrf::prove::state::LAMBDA_2]
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.prove.state.LAMBDA_2 : Std.I64 := 101#i64

/-- [lattice_vrf::prove::state::_]
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.prove.state._ : Result Unit := do
  let sl ← Array.index_usize params.STRETCH_LAYERS 0#usize
  massert (sl.mask_factor = 5#i32)
  let sl1 ← Array.index_usize params.STRETCH_LAYERS 1#usize
  massert (sl1.mask_factor = 10#i32)

/-- [lattice_vrf::prove::state::WEIGHTS]
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.prove.state.WEIGHTS : Result (Array Std.I64 4#usize) := do
  let i ← lift (UScalar.hcast .I64 params.KAPPA)
  let i1 ← i * prove.state.LAMBDA_1
  let i2 ← i1 * prove.state.LAMBDA_2
  let i3 ← prove.state.LAMBDA_1 * prove.state.LAMBDA_2
  ok
    (Array.make 4#usize [ i2, i3, prove.state.LAMBDA_2, prove.state.LAMBDA_1 ])

/-- [lattice_vrf::prove::state::{impl core::clone::Clone for lattice_vrf::prove::state::Masks}::clone]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.Masks.Insts.CoreCloneClone.clone
  (self : prove.state.Masks) : Result prove.state.Masks := do
  let a ←
    core.array.CloneArray.clone (core.clone.CloneallocvecVec
      (core.clone.CloneArray 256#usize core.clone.CloneI32)) self
  ok a

/-- Trait implementation: [lattice_vrf::prove::state::{impl core::clone::Clone for lattice_vrf::prove::state::Masks}]
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.state.Masks.Insts.CoreCloneClone : core.clone.Clone prove.state.Masks
  := {
  clone := prove.state.Masks.Insts.CoreCloneClone.clone
}

/-- [lattice_vrf::prove::state::{impl core::clone::Clone for lattice_vrf::prove::state::State}::clone]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.State.Insts.CoreCloneClone.clone
  (self : prove.state.State) : Result prove.state.State := do
  let r ← expand.Response.Insts.CoreCloneClone.clone self.response
  let m ← prove.state.Masks.Insts.CoreCloneClone.clone self.masks
  ok { response := r, masks := m }

/-- Trait implementation: [lattice_vrf::prove::state::{impl core::clone::Clone for lattice_vrf::prove::state::State}]
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.state.State.Insts.CoreCloneClone : core.clone.Clone prove.state.State
  := {
  clone := prove.state.State.Insts.CoreCloneClone.clone
}

/-- [lattice_vrf::prove::state::draw_masks]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.draw_masks_loop.body
  (i : Std.I32) (iter : core.ops.range.Range Std.Usize) (coins : hash.Stream)
  (masks : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec (Array Std.I32 256#usize))) ((alloc.vec.Vec (Array Std.I32
    256#usize)) × hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (masks, coins))
  | some k =>
    let s ← lift (Array.to_slice tables.Z_TAILS)
    let (first, coins1) ← prove.gauss.sample s coins
    let s1 ← lift (Array.to_slice tables.Z_TAILS)
    let (second, coins2) ← prove.gauss.sample s1 coins1
    let i1 ← i * second
    let mask ← first + i1
    let i2 ← k / ring.DEGREE
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) masks i2
    let i3 ← k % ring.DEGREE
    let a1 ← Array.update a i3 mask
    let v := index_mut_back a1
    ok (cont (iter1, coins2, v))

/-- [lattice_vrf::prove::state::draw_masks]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.draw_masks_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.I32) (coins : hash.Stream)
  (masks : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × hash.Stream)
  := do
  loop
    (fun (iter1, coins1, masks1) => prove.state.draw_masks_loop.body i iter1
      coins1 masks1)
    (iter, coins, masks)

/-- [lattice_vrf::prove::state::draw_masks]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.draw_masks
  (layer : params.StretchLayer) (coins : hash.Stream) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × hash.Stream)
  := do
  let i ← Array.index_usize params.RANKS layer.number
  let i1 ← lift (UScalar.cast .Usize layer.digits)
  let i2 ← i1 + 1#usize
  let rank ← i * i2
  let a := Array.repeat 256#usize 0#i32
  let masks ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      rank
  let i3 ← rank * ring.DEGREE
  prove.state.draw_masks_loop { start := 0#usize, «end» := i3 }
    layer.mask_factor coins masks

/-- [lattice_vrf::prove::state::inner_product]: loop body 1:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.inner_product_loop0_loop0.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some n =>
    let a1 ← Slice.index_usize a i
    let i1 ← Array.index_usize a1 n
    let a2 ← Slice.index_usize b i
    let i2 ← Array.index_usize a2 n
    let i3 ← i1 * i2
    let sum1 ← sum + i3
    ok (cont (iter1, sum1))

/-- [lattice_vrf::prove::state::inner_product]: loop 1:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.inner_product_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (sum : Std.I32) (i : Std.Usize) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => prove.state.inner_product_loop0_loop0.body a b i
      iter1 sum1)
    (iter, sum)

/-- [lattice_vrf::prove::state::inner_product]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.inner_product_loop0.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let sum1 ←
      prove.state.inner_product_loop0_loop0
        { start := 0#usize, «end» := ring.DEGREE } a b sum i
    ok (cont (iter1, sum1))

/-- [lattice_vrf::prove::state::inner_product]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.inner_product_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => prove.state.inner_product_loop0.body a b iter1 sum1)
    (iter, sum)

/-- [lattice_vrf::prove::state::inner_product]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.inner_product
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize)) :
  Result Std.I64
  := do
  let i := Slice.len a
  let sum ←
    prove.state.inner_product_loop0 { start := 0#usize, «end» := i } a b 0#i32
  ok (IScalar.cast .I64 sum)

/-- [lattice_vrf::prove::state::add_multiple]: loop body 1:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.add_multiple_loop0_loop0.body
  (factor : Std.I32) (b : Slice (Array Std.I32 256#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some n =>
    let a1 ← Slice.index_usize b i
    let i1 ← Array.index_usize a1 n
    let i2 ← factor * i1
    let a2 ← Slice.index_usize a i
    let i3 ← Array.index_usize a2 n
    let i4 ← i3 + i2
    let (a3, index_mut_back) ← Slice.index_mut_usize a i
    let a4 ← Array.update a3 n i4
    let s := index_mut_back a4
    ok (cont (iter1, s))

/-- [lattice_vrf::prove::state::add_multiple]: loop 1:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.add_multiple_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (factor : Std.I32) (b : Slice (Array Std.I32 256#usize)) (i : Std.Usize) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, a1) => prove.state.add_multiple_loop0_loop0.body factor b i
      iter1 a1)
    (iter, a)

/-- [lattice_vrf::prove::state::add_multiple]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.add_multiple_loop0.body
  (factor : Std.I32) (b : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let a1 ←
      prove.state.add_multiple_loop0_loop0
        { start := 0#usize, «end» := ring.DEGREE } a factor b i
    ok (cont (iter1, a1))

/-- [lattice_vrf::prove::state::add_multiple]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.add_multiple_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (factor : Std.I32) (b : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, a1) => prove.state.add_multiple_loop0.body factor b iter1 a1)
    (iter, a)

/-- [lattice_vrf::prove::state::add_multiple]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.add_multiple
  (a : Slice (Array Std.I32 256#usize)) (factor : Std.I32)
  (b : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len a
  prove.state.add_multiple_loop0 { start := 0#usize, «end» := i } a factor b

/-- [lattice_vrf::prove::state::multiply_by_x]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.multiply_by_x_loop.body
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let (a1, index_mut_back) ← Slice.index_mut_usize a i
    let a2 ← ring.multiply_by_x a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [lattice_vrf::prove::state::multiply_by_x]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.multiply_by_x_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, a1) => prove.state.multiply_by_x_loop.body iter1 a1)
    (iter, a)

/-- [lattice_vrf::prove::state::multiply_by_x]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.multiply_by_x
  (a : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len a
  prove.state.multiply_by_x_loop { start := 0#usize, «end» := i } a

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::draw]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.State.draw_loop0.body
  (iter : core.ops.range.Range Std.Usize) (coins : hash.Stream)
  (c : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream × (Array
    Std.I32 256#usize)) (hash.Stream × (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, c))
  | some j =>
    let s ← lift (Array.to_slice tables.C_TAILS)
    let (i, coins1) ← prove.gauss.sample s coins
    let i1 ← 2#i32 * i
    let a ← Array.update c j i1
    ok (cont (iter1, coins1, a))

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::draw]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.State.draw_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : hash.Stream)
  (c : Array Std.I32 256#usize) :
  Result (hash.Stream × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, coins1, c1) => prove.state.State.draw_loop0.body iter1 coins1
      c1)
    (iter, coins, c)

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::draw]: loop body 1:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.State.draw_loop1.body
  (iter : core.ops.range.Range Std.Usize) (coins : hash.Stream)
  (z : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec (Array Std.I32 256#usize))) (hash.Stream × (alloc.vec.Vec
    (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, z))
  | some k =>
    let s ← lift (Array.to_slice tables.Z_TAILS)
    let (i, coins1) ← prove.gauss.sample s coins
    let i1 ← k / ring.DEGREE
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) z i1
    let i2 ← k % ring.DEGREE
    let a1 ← Array.update a i2 i
    let v := index_mut_back a1
    ok (cont (iter1, coins1, v))

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::draw]: loop 1:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.State.draw_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : hash.Stream)
  (z : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (hash.Stream × (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, coins1, z1) => prove.state.State.draw_loop1.body iter1 coins1
      z1)
    (iter, coins, z)

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::draw]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.State.draw
  (coins : hash.Stream) : Result (prove.state.State × hash.Stream) := do
  let c := Array.repeat 256#usize 0#i32
  let (coins1, c1) ←
    prove.state.State.draw_loop0 { start := 0#usize, «end» := params.TESTS }
      coins c
  let a := Array.repeat 256#usize 0#i32
  let i ← Array.index_usize params.RANKS 0#usize
  let z ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let i1 ← Array.index_usize params.RANKS 0#usize
  let i2 ← i1 * ring.DEGREE
  let (coins2, z1) ←
    prove.state.State.draw_loop1 { start := 0#usize, «end» := i2 } coins1 z
  let sl ← Array.index_usize params.STRETCH_LAYERS 0#usize
  let (first, coins3) ← prove.state.draw_masks sl coins2
  let sl1 ← Array.index_usize params.STRETCH_LAYERS 1#usize
  let (second, coins4) ← prove.state.draw_masks sl1 coins3
  ok
    ({
       response := { c := c1, z := z1 },
       masks := (Array.make 2#usize [ first, second ])
     }, coins4)

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::inner_product]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.State.inner_product
  (self : prove.state.State) (movement : prove.state.State) :
  Result Std.I64
  := do
  let a ← prove.state.WEIGHTS
  let i ← Array.index_usize a 0#usize
  let s ← lift (Array.to_slice (Array.make 1#usize [ self.response.c ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ movement.response.c ]))
  let i1 ← prove.state.inner_product s s1
  let i2 ← i * i1
  let a1 ← prove.state.WEIGHTS
  let i3 ← Array.index_usize a1 1#usize
  let s2 := alloc.vec.Vec.deref self.response.z
  let s3 := alloc.vec.Vec.deref movement.response.z
  let i4 ← prove.state.inner_product s2 s3
  let i5 ← i3 * i4
  let i6 ← i2 + i5
  let a2 ← prove.state.WEIGHTS
  let i7 ← Array.index_usize a2 2#usize
  let a3 := self.masks
  let v ← Array.index_usize a3 0#usize
  let s4 := alloc.vec.Vec.deref v
  let a4 := movement.masks
  let v1 ← Array.index_usize a4 0#usize
  let s5 := alloc.vec.Vec.deref v1
  let i8 ← prove.state.inner_product s4 s5
  let i9 ← i7 * i8
  let i10 ← i6 + i9
  let a5 ← prove.state.WEIGHTS
  let i11 ← Array.index_usize a5 3#usize
  let v2 ← Array.index_usize a3 1#usize
  let s6 := alloc.vec.Vec.deref v2
  let v3 ← Array.index_usize a4 1#usize
  let s7 := alloc.vec.Vec.deref v3
  let i12 ← prove.state.inner_product s6 s7
  let i13 ← i11 * i12
  i10 + i13

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::add_multiple]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.State.add_multiple_loop.body
  (factor : Std.I32) (movement : prove.state.State)
  (iter : core.ops.range.Range Std.Usize) (self : prove.state.State) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prove.state.State)
    (prove.state.State × prove.state.State))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, movement))
  | some n =>
    let i ← Array.index_usize movement.response.c n
    let i1 ← factor * i
    let i2 ← Array.index_usize self.response.c n
    let i3 ← i2 + i1
    let a ← Array.update self.response.c n i3
    ok (cont (iter1, { self with response := { self.response with c := a } }))

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::add_multiple]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.State.add_multiple_loop
  (iter : core.ops.range.Range Std.Usize) (self : prove.state.State)
  (factor : Std.I32) (movement : prove.state.State) :
  Result (prove.state.State × prove.state.State)
  := do
  loop
    (fun (iter1, self1) => prove.state.State.add_multiple_loop.body factor
      movement iter1 self1)
    (iter, self)

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::add_multiple]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.State.add_multiple
  (self : prove.state.State) (factor : Std.I32) (movement : prove.state.State)
  :
  Result prove.state.State
  := do
  let (self1, movement1) ←
    prove.state.State.add_multiple_loop
      { start := 0#usize, «end» := ring.DEGREE } self factor movement
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self1.response.z)
  let s1 := alloc.vec.Vec.deref movement1.response.z
  let s2 ← prove.state.add_multiple s factor s1
  let a := self1.masks
  let (v, index_mut_back) ← Array.index_mut_usize a 0#usize
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let a1 := movement1.masks
  let v1 ← Array.index_usize a1 0#usize
  let s4 := alloc.vec.Vec.deref v1
  let s5 ← prove.state.add_multiple s3 factor s4
  let v2 := deref_mut_back1 s5
  let a2 := index_mut_back v2
  let (v3, index_mut_back1) ← Array.index_mut_usize a2 1#usize
  let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v3)
  let v4 ← Array.index_usize a1 1#usize
  let s7 := alloc.vec.Vec.deref v4
  let s8 ← prove.state.add_multiple s6 factor s7
  let v5 := deref_mut_back s2
  let v6 := deref_mut_back2 s8
  let a3 := index_mut_back1 v6
  ok { response := { self1.response with z := v5 }, masks := a3 }

/-- [lattice_vrf::prove::state::{lattice_vrf::prove::state::State}::multiply_by_x]:
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
def _root_.lattice_vrf.prove.state.State.multiply_by_x
  (self : prove.state.State) : Result prove.state.State := do
  let a ← ring.multiply_by_x self.response.c
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.response.z)
  let s1 ← prove.state.multiply_by_x s
  let a1 := self.masks
  let (v, index_mut_back) ← Array.index_mut_usize a1 0#usize
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s3 ← prove.state.multiply_by_x s2
  let v1 := deref_mut_back1 s3
  let a2 := index_mut_back v1
  let (v2, index_mut_back1) ← Array.index_mut_usize a2 1#usize
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
  let s5 ← prove.state.multiply_by_x s4
  let v3 := deref_mut_back s1
  let v4 := deref_mut_back2 s5
  let a3 := index_mut_back1 v4
  ok { response := { c := a, z := v3 }, masks := a3 }

end lattice_vrf
