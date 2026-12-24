-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Claim
import VrfRust.LatticeVrf.Funs.Coder
import VrfRust.LatticeVrf.Funs.Ct
import VrfRust.LatticeVrf.Funs.ExpandMessage
import VrfRust.LatticeVrf.Funs.ExpandStretch
import VrfRust.LatticeVrf.Funs.Function
import VrfRust.LatticeVrf.Funs.Hash
import VrfRust.LatticeVrf.Funs.Keys
import VrfRust.LatticeVrf.Funs.Params
import VrfRust.LatticeVrf.Funs.ProveState
import VrfRust.LatticeVrf.Funs.ProveWalk
import VrfRust.LatticeVrf.Funs.Tables
import VrfRust.LatticeVrf.Models.Cache
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]
variable [D : Cache]

/-- [lattice_vrf::function::{lattice_vrf::keys::SecretKey}::evaluate]:
    Source: 'designs/d-lattice/rust/src/function.rs' -/
def _root_.lattice_vrf.function.SecretKey.evaluate
  (self : keys.SecretKey) (input : Slice Std.U8) : Result function.Output := do
  let pk ← keys.SecretKey.public_key self
  let input1 ← function.HashedInput.new pk input
  let s := alloc.vec.Vec.deref self.k
  let a ← function.HashedInput.dot input1 s
  function.HashedInput.output input1 a

/-- [lattice_vrf::keys::{lattice_vrf::keys::SecretKey}::from_seed]:
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
def _root_.lattice_vrf.keys.SecretKey.from_seed
  (seed : Array Std.U8 32#usize) : Result keys.SecretKey := do
  let secrets ← keys.Secrets.new seed
  let «public» ← keys.PublicKey.from_secrets secrets
  let movement ← prove.state.State.movement secrets
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.I32 256#usize))) secrets.s 6#usize
  let s := alloc.vec.Vec.deref v
  let v1 ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI32) s
  ok { seed, k := v1, movement, «public» }

/-- [lattice_vrf::prove::{impl core::clone::Clone for lattice_vrf::prove::Dropped}::clone]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.Dropped.Insts.CoreCloneClone.clone
  (self : prove.Dropped) : Result prove.Dropped := do
  ok self

/-- Trait implementation: [lattice_vrf::prove::{impl core::clone::Clone for lattice_vrf::prove::Dropped}]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.Dropped.Insts.CoreCloneClone : core.clone.Clone prove.Dropped := {
  clone := prove.Dropped.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [lattice_vrf::prove::{impl core::marker::Copy for lattice_vrf::prove::Dropped}]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.Dropped.Insts.CoreMarkerCopy : core.marker.Copy prove.Dropped := {
  cloneInst := prove.Dropped.Insts.CoreCloneClone
}

/-- Trait implementation: [lattice_vrf::prove::{impl core::marker::StructuralPartialEq for lattice_vrf::prove::Dropped}]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.Dropped.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq prove.Dropped := {
}

/-- [lattice_vrf::prove::{impl core::cmp::PartialEq<lattice_vrf::prove::Dropped> for lattice_vrf::prove::Dropped}::eq]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.Dropped.Insts.CoreCmpPartialEqDropped.eq
  (self : prove.Dropped) (other : prove.Dropped) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [lattice_vrf::prove::{impl core::cmp::PartialEq<lattice_vrf::prove::Dropped> for lattice_vrf::prove::Dropped}]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[reducible]
impl_def prove.Dropped.Insts.CoreCmpPartialEqDropped : core.cmp.PartialEq
  prove.Dropped prove.Dropped := {
  eq := prove.Dropped.Insts.CoreCmpPartialEqDropped.eq
  ne := core.cmp.PartialEq.ne.trait_default
    prove.Dropped.Insts.CoreCmpPartialEqDropped
}

/-- [lattice_vrf::prove::{impl core::cmp::Eq for lattice_vrf::prove::Dropped}::assert_fields_are_eq]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.Dropped.Insts.CoreCmpEq.assert_fields_are_eq
  (self : prove.Dropped) : Result Unit := do
  ok ()

/-- Trait implementation: [lattice_vrf::prove::{impl core::cmp::Eq for lattice_vrf::prove::Dropped}]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.Dropped.Insts.CoreCmpEq : core.cmp.Eq prove.Dropped := {
  partialEqInst := prove.Dropped.Insts.CoreCmpPartialEqDropped
  assert_fields_are_eq := prove.Dropped.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [lattice_vrf::prove::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::prove::state::Masks}::cut]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut_loop.body
  (layer : params.StretchLayer) (call : Std.Usize) (width_bits : Std.U32)
  (u : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (self : prove.state.Masks) (result : alloc.vec.Vec (Array Std.I32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prove.state.Masks ×
    (alloc.vec.Vec (Array Std.I32 256#usize))) ((alloc.vec.Vec (Array Std.I32
    256#usize)) × prove.state.Masks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self))
  | some k =>
    let i ← k / ring.DEGREE
    let n ← k % ring.DEGREE
    let a ← Slice.index_usize u i
    let i1 ← Array.index_usize a n
    let i2 ← layer.number - 1#usize
    let v ← Array.index_usize self i2
    let i3 := Slice.len u
    let i4 ← call * i3
    let i5 ← i4 + i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v i5
    let i6 ← Array.index_usize a1 n
    let i7 ← i1 - i6
    let i8 ← i7 >>> width_bits
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) result i
    let a3 ← Array.update a2 n i8
    let v1 := index_mut_back a3
    ok (cont (iter1, self, v1))

/-- [lattice_vrf::prove::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::prove::state::Masks}::cut]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut_loop
  (iter : core.ops.range.Range Std.Usize) (self : prove.state.Masks)
  (layer : params.StretchLayer) (call : Std.Usize) (width_bits : Std.U32)
  (u : Slice (Array Std.I32 256#usize))
  (result : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × prove.state.Masks)
  := do
  loop
    (fun (iter1, self1, result1) =>
      prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut_loop.body layer
      call width_bits u iter1 self1 result1)
    (iter, self, result)

/-- [lattice_vrf::prove::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::prove::state::Masks}::cut]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut
  (self : prove.state.Masks) (layer : params.StretchLayer) (call : Std.Usize)
  (width_bits : Std.U32) (u : Slice (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × prove.state.Masks)
  := do
  let a := Array.repeat 256#usize 0#i32
  let i := Slice.len u
  let result ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let i1 := Slice.len u
  let i2 ← i1 * ring.DEGREE
  prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut_loop
    { start := 0#usize, «end» := i2 } self layer call width_bits u result

/-- [lattice_vrf::prove::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::prove::Hinting}::cut]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut_loop.body
  (layer : params.StretchLayer) (width_bits : Std.U32)
  (u : Slice (Array Std.I32 256#usize))
  (result : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (e : coder.Encoder) (b : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coder.Encoder × Bool)
    (coder.Encoder × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, b))
  | some k =>
    let i ← k / ring.DEGREE
    let i1 ← k % ring.DEGREE
    let a ← Slice.index_usize u i
    let x ← Array.index_usize a i1
    let i2 ← k / ring.DEGREE
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) result i2
    let i3 ← k % ring.DEGREE
    let wanted ← Array.index_usize a1 i3
    let bucket ← expand.stretch.bucket x width_bits layer.hint_step
    let (e1, iter2, hint) ←
      if bucket < expand.stretch.HINT_BUCKETS
      then
        do
        let i4 ← expand.stretch.with_hint x width_bits 0#i32
        let hint1 ← if wanted != i4
                    then ok 1#i32
                    else ok 0#i32
        let a2 ← coder.hint_table bucket
        let s ← lift (Array.to_slice a2)
        let i5 ← lift (IScalar.hcast .Usize hint1)
        let e2 ← coder.Encoder.write e s i5
        ok (e2, iter1, hint1)
      else ok (e, iter1, 0#i32)
    let i4 ← expand.stretch.with_hint x width_bits hint
    ok (cont (iter2, e1, b && (i4 = wanted)))

/-- [lattice_vrf::prove::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::prove::Hinting}::cut]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut_loop
  (iter : core.ops.range.Range Std.Usize) (e : coder.Encoder) (b : Bool)
  (layer : params.StretchLayer) (width_bits : Std.U32)
  (u : Slice (Array Std.I32 256#usize))
  (result : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (coder.Encoder × Bool)
  := do
  loop
    (fun (iter1, e1, b1) =>
      prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut_loop.body layer
      width_bits u result iter1 e1 b1)
    (iter, e, b)

/-- [lattice_vrf::prove::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::prove::Hinting}::cut]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut
  (self : prove.Hinting) (layer : params.StretchLayer) (call : Std.Usize)
  (width_bits : Std.U32) (u : Slice (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × prove.Hinting)
  := do
  let (result, m) ←
    prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut self.masks layer
      call width_bits u
  let i := Slice.len u
  let i1 ← i * ring.DEGREE
  let (e, b) ←
    prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut_loop
      { start := 0#usize, «end» := i1 } self.encoder self.hints_suffice layer
      width_bits u result
  ok (result, { masks := m, encoder := e, hints_suffice := b })

/-- Trait implementation: [lattice_vrf::prove::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::prove::Hinting}]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.Hinting.Insts.Lattice_vrfExpandStretchCut : expand.stretch.Cut
  prove.Hinting := {
  cut := prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut
}

/-- [lattice_vrf::prove::encode]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.encode_loop0.body
  (state : prove.state.State) (iter : core.ops.range.Range Std.Usize)
  (encoder : coder.Encoder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coder.Encoder)
    (prove.state.State × coder.Encoder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (state, encoder))
  | some j =>
    let s ← lift (Array.to_slice tables.C_TABLE)
    let i ← Array.index_usize state.response.c j
    let i1 ← i + params.C_BOUND
    let i2 ← lift (IScalar.hcast .Usize i1)
    let encoder1 ← coder.Encoder.write encoder s i2
    ok (cont (iter1, encoder1))

/-- [lattice_vrf::prove::encode]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (state : prove.state.State)
  (encoder : coder.Encoder) :
  Result (prove.state.State × coder.Encoder)
  := do
  loop
    (fun (iter1, encoder1) => prove.encode_loop0.body state iter1 encoder1)
    (iter, encoder)

/-- [lattice_vrf::prove::encode]: loop body 1:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.encode_loop1.body
  (state : prove.state.State) (iter : core.ops.range.Range Std.Usize)
  (encoder : coder.Encoder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coder.Encoder)
    (prove.state.State × coder.Encoder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (state, encoder))
  | some k =>
    let s ← lift (Array.to_slice tables.Z_TABLE)
    let i ← k / ring.DEGREE
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) state.response.z i
    let i1 ← k % ring.DEGREE
    let i2 ← Array.index_usize a i1
    let i3 ← i2 + params.Z_BOUND
    let i4 ← lift (IScalar.hcast .Usize i3)
    let encoder1 ← coder.Encoder.write encoder s i4
    ok (cont (iter1, encoder1))

/-- [lattice_vrf::prove::encode]: loop 1:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (state : prove.state.State)
  (encoder : coder.Encoder) :
  Result (prove.state.State × coder.Encoder)
  := do
  loop
    (fun (iter1, encoder1) => prove.encode_loop1.body state iter1 encoder1)
    (iter, encoder)

/-- [lattice_vrf::prove::encode]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.encode
  (key : keys.PublicKey) (state : prove.state.State) :
  Result (Option (Array Std.U8 852#usize))
  := do
  let encoder ← coder.Encoder.new
  let (state1, encoder1) ←
    prove.encode_loop0 { start := 0#usize, «end» := params.TESTS } state
      encoder
  let i ← Array.index_usize params.RANKS 0#usize
  let i1 ← i * ring.DEGREE
  let (state2, encoder2) ←
    prove.encode_loop1 { start := 0#usize, «end» := i1 } state1 encoder1
  let (_, form) ←
    expand.stretch.stretch prove.Hinting.Insts.Lattice_vrfExpandStretchCut key
      state2.response
      { masks := state2.masks, encoder := encoder2, hints_suffice := true }
  if form.hints_suffice
  then coder.Encoder.finish form.encoder
  else ok none

/-- [lattice_vrf::prove::is_bounded]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.is_bounded_loop0.body
  (response : expand.Response) (iter : core.ops.range.Range Std.Usize)
  (checks : ct.RangeChecks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks)
    (expand.Response × ct.RangeChecks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (response, checks))
  | some n =>
    let i ← Array.index_usize response.c n
    let i1 ← -. params.C_BOUND
    let checks1 ← ct.RangeChecks.within checks i i1 params.C_BOUND
    ok (cont (iter1, checks1))

/-- [lattice_vrf::prove::is_bounded]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.is_bounded_loop0
  (iter : core.ops.range.Range Std.Usize) (response : expand.Response)
  (checks : ct.RangeChecks) :
  Result (expand.Response × ct.RangeChecks)
  := do
  loop
    (fun (iter1, checks1) => prove.is_bounded_loop0.body response iter1
      checks1)
    (iter, checks)

/-- [lattice_vrf::prove::is_bounded]: loop body 1:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.is_bounded_loop1.body
  (response : expand.Response) (iter : core.ops.range.Range Std.Usize)
  (checks : ct.RangeChecks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ct.RangeChecks)
    ct.RangeChecks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done checks)
  | some k =>
    let i ← k / ring.DEGREE
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) response.z i
    let i1 ← k % ring.DEGREE
    let i2 ← Array.index_usize a i1
    let i3 ← -. params.Z_BOUND
    let checks1 ← ct.RangeChecks.within checks i2 i3 params.Z_BOUND
    ok (cont (iter1, checks1))

/-- [lattice_vrf::prove::is_bounded]: loop 1:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.is_bounded_loop1
  (iter : core.ops.range.Range Std.Usize) (response : expand.Response)
  (checks : ct.RangeChecks) :
  Result ct.RangeChecks
  := do
  loop
    (fun (iter1, checks1) => prove.is_bounded_loop1.body response iter1
      checks1)
    (iter, checks)

/-- [lattice_vrf::prove::is_bounded]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.is_bounded (response : expand.Response) : Result ct.Choice := do
  let checks ← ct.RangeChecks.new
  let (response1, checks1) ←
    prove.is_bounded_loop0 { start := 0#usize, «end» := ring.DEGREE } response
      checks
  let i ← Array.index_usize params.RANKS 0#usize
  let i1 ← i * ring.DEGREE
  let checks2 ←
    prove.is_bounded_loop1 { start := 0#usize, «end» := i1 } response1 checks1
  ct.RangeChecks.passed checks2

/-- Trait implementation: [lattice_vrf::prove::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::prove::state::Masks}]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.state.Masks.Insts.Lattice_vrfExpandStretchCut : expand.stretch.Cut
  prove.state.Masks := {
  cut := prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut
}

/-- [lattice_vrf::prove::expand]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.expand
  (key : keys.PublicKey) (input : function.HashedInput) (claim1 : claim.Claim)
  (state : prove.state.State) :
  Result (expand.message.FirstMessage × prove.state.State)
  := do
  let (stretched, m) ←
    expand.stretch.stretch prove.state.Masks.Insts.Lattice_vrfExpandStretchCut
      key state.response state.masks
  let fm ←
    expand.message.first_message key input claim1 state.response.c stretched
  ok (fm, { state with masks := m })

/-- [lattice_vrf::prove::attempt]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.attempt
  (key : keys.PublicKey) (input : function.HashedInput) (claim1 : claim.Claim)
  (movement : prove.state.State) (coins : hash.Stream) :
  Result ((core.result.Result (Array Std.U8 852#usize) prove.Dropped) ×
    hash.Stream)
  := do
  let (state, coins1) ← prove.state.State.draw coins
  let (fm, state1) ← prove.expand key input claim1 state
  let challenge ← expand.message.challenge input fm
  let (c, state2, coins2) ← prove.walk.walk state1 movement challenge coins1
  let b ← ct.Choice.declassify c
  if b
  then
    let c1 ← prove.is_bounded state2.response
    let b1 ← ct.Choice.declassify c1
    if b1
    then
      let (fm1, state3) ← prove.expand key input claim1 state2
      let b2 ← ct.Choice.declassify fm1.guard_passed
      if b2
      then
        let o ← prove.encode key state3
        match o with
        | none => ok (core.result.Result.Err prove.Dropped.Code, coins2)
        | some body => ok (core.result.Result.Ok body, coins2)
      else ok (core.result.Result.Err prove.Dropped.Guard, coins2)
    else ok (core.result.Result.Err prove.Dropped.Bound, coins2)
  else ok (core.result.Result.Err prove.Dropped.Walk, coins2)

/-- [lattice_vrf::prove::{lattice_vrf::keys::SecretKey}::prove_observed]: loop body 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.prove.SecretKey.prove_observed_loop.body
  (s : prove.state.State) (key : keys.PublicKey) (input : function.HashedInput)
  (claim1 : claim.Claim) (iter : core.ops.range.Range Std.U16)
  (dropped : alloc.vec.Vec prove.Dropped) (seed : Array Std.U8 66#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    prove.Dropped) × (Array Std.U8 66#usize)) ((core.result.Result verify.Proof
    error.Error) × (alloc.vec.Vec prove.Dropped)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none =>
    ok (done (core.result.Result.Err error.Error.ProvingFailed, dropped))
  | some counter =>
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) seed
        { start := 64#usize }
    let a ← lift (core.num.U16.to_le_bytes counter)
    let s2 ← lift (Array.to_slice a)
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let seed1 := index_mut_back s3
    let s4 ← lift (Array.to_slice seed1)
    let coins ← hash.InputHash.stream input.hash hash.COINS s4
    let (r, _) ← prove.attempt key input claim1 s coins
    match r with
    | core.result.Result.Ok body =>
      ok (done (core.result.Result.Ok { body, claim := claim1 }, dropped))
    | core.result.Result.Err step =>
      let dropped1 ← alloc.vec.Vec.push dropped step
      ok (cont (iter1, dropped1, seed1))

/-- [lattice_vrf::prove::{lattice_vrf::keys::SecretKey}::prove_observed]: loop 0:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[rust_loop]
def _root_.lattice_vrf.prove.SecretKey.prove_observed_loop
  (iter : core.ops.range.Range Std.U16) (s : prove.state.State)
  (dropped : alloc.vec.Vec prove.Dropped) (key : keys.PublicKey)
  (input : function.HashedInput) (claim1 : claim.Claim)
  (seed : Array Std.U8 66#usize) :
  Result ((core.result.Result verify.Proof error.Error) × (alloc.vec.Vec
    prove.Dropped))
  := do
  loop
    (fun (iter1, dropped1, seed1) => prove.SecretKey.prove_observed_loop.body s
      key input claim1 iter1 dropped1 seed1)
    (iter, dropped, seed)

/-- [lattice_vrf::prove::{lattice_vrf::keys::SecretKey}::prove_observed]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.SecretKey.prove_observed
  (self : keys.SecretKey) (input : Slice Std.U8)
  (randomness : Array Std.U8 32#usize) (dropped : alloc.vec.Vec prove.Dropped)
  :
  Result ((core.result.Result verify.Proof error.Error) × (alloc.vec.Vec
    prove.Dropped))
  := do
  let key ← keys.SecretKey.public_key self
  let input1 ← function.HashedInput.new key input
  let s := alloc.vec.Vec.deref self.k
  let a ← function.HashedInput.dot input1 s
  let o ← claim.Claim.shortest a
  match o with
  | none => ok (core.result.Result.Err error.Error.ProvingFailed, dropped)
  | some claim1 =>
    let seed := Array.repeat 66#usize 0#u8
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) seed
        { «end» := 32#usize }
    let s2 ← lift (Array.to_slice self.seed)
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let seed1 := index_mut_back s3
    let (s4, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) seed1
        { start := 32#usize, «end» := 64#usize }
    let s5 ← lift (Array.to_slice randomness)
    let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
    let seed2 := index_mut_back1 s6
    prove.SecretKey.prove_observed_loop
      { start := 0#u16, «end» := params.MAX_ATTEMPTS } self.movement dropped
      key input1 claim1 seed2

/-- [lattice_vrf::prove::{lattice_vrf::keys::SecretKey}::prove]:
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
def _root_.lattice_vrf.prove.SecretKey.prove
  (self : keys.SecretKey) (input : Slice Std.U8)
  (randomness : Array Std.U8 32#usize) :
  Result (core.result.Result verify.Proof error.Error)
  := do
  let (r, _) ←
    prove.SecretKey.prove_observed self input randomness (alloc.vec.Vec.new
      prove.Dropped)
  ok r

end lattice_vrf
