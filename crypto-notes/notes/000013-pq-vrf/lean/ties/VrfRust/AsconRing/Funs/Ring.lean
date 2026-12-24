-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.BackendMod
import VrfRust.AsconRing.Funs.Params
import VrfRust.AsconRing.Funs.PrimitivesField
import VrfRust.AsconRing.Funs.PrimitivesSecret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::ring::pack]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
def _root_.ascon_ring_vrf.ring.pack
  (key : keys.PublicKey) : Result (Array primitives.field.Gf128 3#usize) := do
  let i ← Array.index_usize key 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← Array.index_usize key 1#usize
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 64#i32
  let i5 ← lift (i1 ||| i4)
  let i6 ← Array.index_usize key 2#usize
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← Array.index_usize key 3#usize
  let i9 ← lift (UScalar.cast .U128 i8)
  let i10 ← i9 <<< 64#i32
  let i11 ← lift (i7 ||| i10)
  let i12 ← Array.index_usize key 4#usize
  let i13 ← lift (UScalar.cast .U128 i12)
  ok (Array.make 3#usize [ i5, i11, i13 ])

/-- [ascon_ring_vrf::ring::PLACES]
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.ring.PLACES : Std.Usize := 1152#usize

/-- [ascon_ring_vrf::ring::{ascon_ring_vrf::ring::Ring}::table]: loop body 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.ring.Ring.table_loop.body
  (self : ring.Ring) (weights : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128)) (alloc.vec.Vec primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some place =>
    let member ←
      if place < params.RING_SIZE
      then ok place
      else params.RING_SIZE - 1#usize
    let pk ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keys.PublicKey) self.keys member
    let a ← ring.pack pk
    let s ← lift (Array.to_slice a)
    let g ← backend.dot s weights
    let table1 ← alloc.vec.Vec.push table g
    ok (cont (iter1, table1))

/-- [ascon_ring_vrf::ring::{ascon_ring_vrf::ring::Ring}::table]: loop 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.ring.Ring.table_loop
  (iter : core.ops.range.Range Std.Usize) (self : ring.Ring)
  (weights : Slice primitives.field.Gf128)
  (table : alloc.vec.Vec primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, table1) => ring.Ring.table_loop.body self weights iter1
      table1)
    (iter, table)

/-- [ascon_ring_vrf::ring::{ascon_ring_vrf::ring::Ring}::table]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
def _root_.ascon_ring_vrf.ring.Ring.table
  (self : ring.Ring) (weights : Slice primitives.field.Gf128) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  let table := alloc.vec.Vec.with_capacity primitives.field.Gf128 ring.PLACES
  ring.Ring.table_loop { start := 0#usize, «end» := ring.PLACES } self weights
    table

/-- [ascon_ring_vrf::ring::PACKED_KEY_LEN]
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.ring.PACKED_KEY_LEN : Std.Usize := 3#usize

/-- [ascon_ring_vrf::ring::fold]: loop body 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.ring.fold_loop0.body
  (vector : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize) (last : primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    primitives.field.Gf128) primitives.field.Gf128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let g ← Slice.index_usize vector i
    let last1 ←
      primitives.field.Gf128.Insts.CoreOpsArithAddAssignGf128.add_assign last g
    ok (cont (iter1, last1))

/-- [ascon_ring_vrf::ring::fold]: loop 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.ring.fold_loop0
  (iter : core.ops.range.Range Std.Usize)
  (vector : Slice primitives.field.Gf128) (last : primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  loop
    (fun (iter1, last1) => ring.fold_loop0.body vector iter1 last1)
    (iter, last)

/-- [ascon_ring_vrf::ring::fold]: loop body 1:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.ring.fold_loop1.body
  (vector : Slice primitives.field.Gf128) (last : primitives.field.Gf128)
  (radix : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (level : Slice primitives.field.Gf128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    primitives.field.Gf128)) (Slice primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done level)
  | some i =>
    let i1 ← radix * i
    let i2 ← i1 + radix
    let «end» ← i2 - 1#usize
    let i3 ← radix * i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.field.Gf128) level { start := i3, «end» }
    let g ← backend.dot vector s
    let g1 ← Slice.index_usize level «end»
    let g2 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul last g1
    let g3 ← primitives.field.Gf128.Insts.CoreOpsArithAddGf128Gf128.add g g2
    let s1 ← Slice.update level i g3
    ok (cont (iter1, s1))

/-- [ascon_ring_vrf::ring::fold]: loop 1:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.ring.fold_loop1
  (iter : core.ops.range.Range Std.Usize)
  (vector : Slice primitives.field.Gf128)
  (level : Slice primitives.field.Gf128) (last : primitives.field.Gf128)
  (radix : Std.Usize) :
  Result (Slice primitives.field.Gf128)
  := do
  loop
    (fun (iter1, level1) => ring.fold_loop1.body vector last radix iter1
      level1)
    (iter, level)

/-- [ascon_ring_vrf::ring::fold]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
def _root_.ascon_ring_vrf.ring.fold
  (vector : Slice primitives.field.Gf128)
  (level : Slice primitives.field.Gf128) (len : Std.Usize) :
  Result (Slice primitives.field.Gf128)
  := do
  let i := Slice.len vector
  let last ←
    ring.fold_loop0 { start := 0#usize, «end» := i } vector
      primitives.field.Gf128.ONE
  let i1 := Slice.len vector
  let radix ← i1 + 1#usize
  ring.fold_loop1 { start := 0#usize, «end» := len } vector level last radix

/-- [ascon_ring_vrf::ring::look_up]: loop body 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.ring.look_up_loop.body
  (selector : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec primitives.field.Gf128) (len : Std.Usize)
  (offset : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    primitives.field.Gf128) × Std.Usize × Std.Usize) (alloc.vec.Vec
    primitives.field.Gf128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some vector =>
    let radix ← Array.index_usize params.SELECTOR_LENGTHS vector
    let len1 ← len / radix
    let i ← offset + radix
    let i1 ← i - 1#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        primitives.field.Gf128) selector { start := offset, «end» := i1 }
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ← ring.fold s s1 len1
    let i2 ← radix - 1#usize
    let offset1 ← offset + i2
    let v1 := deref_mut_back s2
    ok (cont (iter1, v1, len1, offset1))

/-- [ascon_ring_vrf::ring::look_up]: loop 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.ring.look_up_loop
  (iter : core.ops.range.Range Std.Usize)
  (selector : Slice primitives.field.Gf128)
  (v : alloc.vec.Vec primitives.field.Gf128) (len : Std.Usize)
  (offset : Std.Usize) :
  Result (alloc.vec.Vec primitives.field.Gf128)
  := do
  loop
    (fun (iter1, v1, len1, offset1) => ring.look_up_loop.body selector iter1 v1
      len1 offset1)
    (iter, v, len, offset)

/-- [ascon_ring_vrf::ring::look_up]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
def _root_.ascon_ring_vrf.ring.look_up
  (selector : Slice primitives.field.Gf128)
  (table : Slice primitives.field.Gf128) :
  Result primitives.field.Gf128
  := do
  let v ←
    alloc.slice.Slice.to_vec primitives.field.Gf128.Insts.CoreCloneClone table
  let len := Slice.len table
  let v1 ←
    ring.look_up_loop { start := 0#usize, «end» := params.DEGREE } selector v
      len 0#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    primitives.field.Gf128) v1 0#usize

/-- [ascon_ring_vrf::ring::one_hot]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
def _root_.ascon_ring_vrf.ring.one_hot
  (selector : Slice primitives.field.Gf128) :
  Result (Array primitives.field.Gf128 2#usize)
  := do
  let g ← Slice.index_usize selector 1#usize
  let g1 ← Slice.index_usize selector 0#usize
  let g2 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g g1
  let g3 ← Slice.index_usize selector 3#usize
  let g4 ← Slice.index_usize selector 2#usize
  let g5 ← primitives.field.Gf128.Insts.CoreOpsArithMulGf128Gf128.mul g3 g4
  ok (Array.make 2#usize [ g2, g5 ])

/-- [ascon_ring_vrf::ring::ONE_HOT_CONSTRAINTS]
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.ring.ONE_HOT_CONSTRAINTS : Std.Usize := 2#usize

/-- [ascon_ring_vrf::ring::selector_bits]: loop body 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.ring.selector_bits_loop.body
  (iter : core.ops.range.Range Std.Usize) (index : Std.Usize) (bits : Std.U64)
  (offset : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U64 ×
    Std.Usize) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some vector =>
    let length ← Array.index_usize params.SELECTOR_LENGTHS vector
    let i ← length - 1#usize
    let i1 ← 1#u64 <<< i
    let committed ← i1 - 1#u64
    let i2 ← index % length
    let i3 ← 1#u64 <<< i2
    let i4 ← lift (i3 &&& committed)
    let i5 ← i4 <<< offset
    let bits1 ← lift (bits ||| i5)
    let index1 ← index / length
    let i6 ← length - 1#usize
    let offset1 ← offset + i6
    ok (cont (iter1, index1, bits1, offset1))

/-- [ascon_ring_vrf::ring::selector_bits]: loop 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.ring.selector_bits_loop
  (iter : core.ops.range.Range Std.Usize) (index : Std.Usize) (bits : Std.U64)
  (offset : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (iter1, index1, bits1, offset1) => ring.selector_bits_loop.body iter1
      index1 bits1 offset1)
    (iter, index, bits, offset)

/-- [ascon_ring_vrf::ring::selector_bits]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.ring.selector_bits (index : Std.Usize) : Result Std.U64 := do
  ring.selector_bits_loop { start := 0#usize, «end» := params.DEGREE } index
    0#u64 0#usize

/-- [ascon_ring_vrf::ring::{ascon_ring_vrf::ring::Ring}::selector_for]: loop body 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.ring.Ring.selector_for_loop.body
  (v : alloc.vec.Vec keys.PublicKey) (iter : core.ops.range.Range Std.Usize)
  (key : keys.PublicKey) (selector : Std.U64) (found : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keys.PublicKey ×
    Std.U64 × Std.U64) (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (selector, found))
  | some index =>
    let pk ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keys.PublicKey) v index
    let same ← primitives.secret.equal_mask pk key
    let i ← ring.selector_bits index
    let i1 ← lift (selector ^^^ i)
    let i2 ← lift (i1 &&& same)
    let selector1 ← lift (selector ^^^ i2)
    let found1 ← lift (found ||| same)
    ok (cont (iter1, key, selector1, found1))

/-- [ascon_ring_vrf::ring::{ascon_ring_vrf::ring::Ring}::selector_for]: loop 0:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.ring.Ring.selector_for_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keys.PublicKey)
  (key : keys.PublicKey) (selector : Std.U64) (found : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, key1, selector1, found1) => ring.Ring.selector_for_loop.body v
      iter1 key1 selector1 found1)
    (iter, key, selector, found)

/-- [ascon_ring_vrf::ring::{ascon_ring_vrf::ring::Ring}::selector_for]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
def _root_.ascon_ring_vrf.ring.Ring.selector_for
  (self : ring.Ring) (key : keys.PublicKey) :
  Result (core.result.Result Std.U64 error.Error)
  := do
  let i := alloc.vec.Vec.len self.keys
  let (selector, found) ←
    ring.Ring.selector_for_loop { start := 0#usize, «end» := i } self.keys key
      0#u64 0#u64
  if found = 0#u64
  then ok (core.result.Result.Err error.Error.NotInRing)
  else ok (core.result.Result.Ok selector)

/-- [ascon_ring_vrf::keys::{impl core::clone::Clone for ascon_ring_vrf::keys::PublicKey}::clone]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.PublicKey.Insts.CoreCloneClone.clone
  (self : keys.PublicKey) : Result keys.PublicKey := do
  ok self

/-- Trait implementation: [ascon_ring_vrf::keys::{impl core::clone::Clone for ascon_ring_vrf::keys::PublicKey}]
    Source: 'designs/d-ring/rust/src/keys.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.keys.PublicKey.Insts.CoreCloneClone : core.clone.Clone keys.PublicKey := {
  clone := keys.PublicKey.Insts.CoreCloneClone.clone
}

/-- [ascon_ring_vrf::ring::{ascon_ring_vrf::ring::Ring}::new]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
def _root_.ascon_ring_vrf.ring.Ring.new
  (keys1 : Slice keys.PublicKey) :
  Result (core.result.Result ring.Ring error.Error)
  := do
  let i := Slice.len keys1
  if i != params.RING_SIZE
  then
    let i1 := Slice.len keys1
    ok (core.result.Result.Err (error.Error.RingSize i1))
  else
    let v ← alloc.slice.Slice.to_vec keys.PublicKey.Insts.CoreCloneClone keys1
    let a ← oracle.ring keys1
    ok (core.result.Result.Ok { keys := v, hash := a })

/-- [ascon_ring_vrf::ring::{ascon_ring_vrf::ring::Ring}::keys]:
    Source: 'designs/d-ring/rust/src/ring.rs' -/
def _root_.ascon_ring_vrf.ring.Ring.impl.keys
  (self : ring.Ring) : Result (Slice keys.PublicKey) := do
  ok (alloc.vec.Vec.deref self.keys)

end ascon_ring_vrf
