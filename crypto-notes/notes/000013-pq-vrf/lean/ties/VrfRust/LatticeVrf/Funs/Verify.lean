-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
import VrfRust.LatticeVrf.Funs.Claim
import VrfRust.LatticeVrf.Funs.Coder
import VrfRust.LatticeVrf.Funs.ExpandMessage
import VrfRust.LatticeVrf.Funs.ExpandStretch
import VrfRust.LatticeVrf.Funs.Function
import VrfRust.LatticeVrf.Funs.Params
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

/-- [lattice_vrf::verify::{impl core::clone::Clone for lattice_vrf::verify::Proof}::clone]:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
def _root_.lattice_vrf.verify.Proof.Insts.CoreCloneClone.clone
  (self : verify.Proof) : Result verify.Proof := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.body
  let c ← claim.Claim.Insts.CoreCloneClone.clone self.claim
  ok { body := a, claim := c }

/-- Trait implementation: [lattice_vrf::verify::{impl core::clone::Clone for lattice_vrf::verify::Proof}]
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[reducible]
def _root_.lattice_vrf.verify.Proof.Insts.CoreCloneClone : core.clone.Clone verify.Proof := {
  clone := verify.Proof.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [lattice_vrf::verify::{impl core::marker::StructuralPartialEq for lattice_vrf::verify::Proof}]
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[reducible]
def _root_.lattice_vrf.verify.Proof.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq verify.Proof := {
}

/-- [lattice_vrf::verify::{impl core::cmp::PartialEq<lattice_vrf::verify::Proof> for lattice_vrf::verify::Proof}::eq]:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
def _root_.lattice_vrf.verify.Proof.Insts.CoreCmpPartialEqProof.eq
  (self : verify.Proof) (other : verify.Proof) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.body
      other.body
  if b
  then claim.Claim.Insts.CoreCmpPartialEqClaim.eq self.claim other.claim
  else ok false

/-- Trait implementation: [lattice_vrf::verify::{impl core::cmp::PartialEq<lattice_vrf::verify::Proof> for lattice_vrf::verify::Proof}]
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[reducible]
impl_def verify.Proof.Insts.CoreCmpPartialEqProof : core.cmp.PartialEq
  verify.Proof verify.Proof := {
  eq := verify.Proof.Insts.CoreCmpPartialEqProof.eq
  ne := core.cmp.PartialEq.ne.trait_default
    verify.Proof.Insts.CoreCmpPartialEqProof
}

/-- [lattice_vrf::verify::{impl core::cmp::Eq for lattice_vrf::verify::Proof}::assert_fields_are_eq]:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
def _root_.lattice_vrf.verify.Proof.Insts.CoreCmpEq.assert_fields_are_eq
  (self : verify.Proof) : Result Unit := do
  ok ()

/-- Trait implementation: [lattice_vrf::verify::{impl core::cmp::Eq for lattice_vrf::verify::Proof}]
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[reducible]
def _root_.lattice_vrf.verify.Proof.Insts.CoreCmpEq : core.cmp.Eq verify.Proof := {
  partialEqInst := verify.Proof.Insts.CoreCmpPartialEqProof
  assert_fields_are_eq := verify.Proof.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [lattice_vrf::verify::{lattice_vrf::verify::Proof}::MAX_BYTES]
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf.verify.Proof.MAX_BYTES : Result Std.Usize :=
  params.BODY_BYTES + params.MAX_CLAIM_BYTES

/-- [lattice_vrf::verify::{lattice_vrf::verify::Proof}::from_bytes]:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
def _root_.lattice_vrf.verify.Proof.from_bytes
  (bytes : Slice Std.U8) :
  Result (core.result.Result verify.Proof error.Error)
  := do
  let i := Slice.len bytes
  if i < params.BODY_BYTES
  then ok (core.result.Result.Err error.Error.ProofLength)
  else
    let body := Array.repeat 852#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut body)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := params.BODY_BYTES }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := params.BODY_BYTES }
    let r ← claim.Claim.from_bytes s3
    match r with
    | core.result.Result.Ok claim1 =>
      let body1 := to_slice_mut_back s2
      ok (core.result.Result.Ok { body := body1, claim := claim1 })
    | core.result.Result.Err error1 => ok (core.result.Result.Err error1)

/-- [lattice_vrf::verify::{lattice_vrf::verify::Proof}::to_bytes]:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
def _root_.lattice_vrf.verify.Proof.to_bytes
  (self : verify.Proof) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.body)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← claim.Claim.as_bytes self.claim
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1

/-- [lattice_vrf::verify::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::coder::Decoder}::cut]: loop body 0:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut_loop.body
  (layer : params.StretchLayer) (width_bits : Std.U32)
  (u : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (self : coder.Decoder) (result : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coder.Decoder ×
    (alloc.vec.Vec (Array Std.I32 256#usize))) ((alloc.vec.Vec (Array Std.I32
    256#usize)) × coder.Decoder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self))
  | some k =>
    let i ← k / ring.DEGREE
    let i1 ← k % ring.DEGREE
    let a ← Slice.index_usize u i
    let x ← Array.index_usize a i1
    let bucket ← expand.stretch.bucket x width_bits layer.hint_step
    let (self1, hint) ←
      if bucket < expand.stretch.HINT_BUCKETS
      then
        do
        let a1 ← coder.hint_table bucket
        let s ← lift (Array.to_slice a1)
        let (i2, self2) ← coder.Decoder.read self s
        let hint1 ← lift (UScalar.hcast .I32 i2)
        ok (self2, hint1)
      else ok (self, 0#i32)
    let i2 ← expand.stretch.with_hint x width_bits hint
    let i3 ← k / ring.DEGREE
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) result i3
    let i4 ← k % ring.DEGREE
    let a2 ← Array.update a1 i4 i2
    let v := index_mut_back a2
    ok (cont (iter1, self1, v))

/-- [lattice_vrf::verify::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::coder::Decoder}::cut]: loop 0:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[rust_loop]
def _root_.lattice_vrf.coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut_loop
  (iter : core.ops.range.Range Std.Usize) (self : coder.Decoder)
  (layer : params.StretchLayer) (width_bits : Std.U32)
  (u : Slice (Array Std.I32 256#usize))
  (result : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × coder.Decoder)
  := do
  loop
    (fun (iter1, self1, result1) =>
      coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut_loop.body layer
      width_bits u iter1 self1 result1)
    (iter, self, result)

/-- [lattice_vrf::verify::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::coder::Decoder}::cut]:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
def _root_.lattice_vrf.coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut
  (self : coder.Decoder) (layer : params.StretchLayer) (_call : Std.Usize)
  (width_bits : Std.U32) (u : Slice (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × coder.Decoder)
  := do
  let a := Array.repeat 256#usize 0#i32
  let i := Slice.len u
  let result ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let i1 := Slice.len u
  let i2 ← i1 * ring.DEGREE
  coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut_loop
    { start := 0#usize, «end» := i2 } self layer width_bits u result

/-- Trait implementation: [lattice_vrf::verify::{impl lattice_vrf::expand::stretch::Cut for lattice_vrf::coder::Decoder}]
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[reducible]
def _root_.lattice_vrf.coder.Decoder.Insts.Lattice_vrfExpandStretchCut : expand.stretch.Cut
  coder.Decoder := {
  cut := coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut
}

/-- [lattice_vrf::verify::decode]: loop body 0:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.verify.decode_loop0.body
  (iter : core.ops.range.Range Std.Usize) (decoder : coder.Decoder)
  (c : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coder.Decoder ×
    (Array Std.I32 256#usize)) (coder.Decoder × (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (decoder, c))
  | some j =>
    let s ← lift (Array.to_slice tables.C_TABLE)
    let (i, decoder1) ← coder.Decoder.read decoder s
    let i1 ← lift (UScalar.hcast .I32 i)
    let i2 ← i1 - params.C_BOUND
    let a ← Array.update c j i2
    ok (cont (iter1, decoder1, a))

/-- [lattice_vrf::verify::decode]: loop 0:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[rust_loop]
def _root_.lattice_vrf.verify.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (decoder : coder.Decoder)
  (c : Array Std.I32 256#usize) :
  Result (coder.Decoder × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, decoder1, c1) => verify.decode_loop0.body iter1 decoder1 c1)
    (iter, decoder, c)

/-- [lattice_vrf::verify::decode]: loop body 1:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[rust_loop_body]
def _root_.lattice_vrf.verify.decode_loop1.body
  (iter : core.ops.range.Range Std.Usize) (decoder : coder.Decoder)
  (z : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coder.Decoder ×
    (alloc.vec.Vec (Array Std.I32 256#usize))) (coder.Decoder × (alloc.vec.Vec
    (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (decoder, z))
  | some k =>
    let s ← lift (Array.to_slice tables.Z_TABLE)
    let (i, decoder1) ← coder.Decoder.read decoder s
    let i1 ← lift (UScalar.hcast .I32 i)
    let x ← i1 - params.Z_BOUND
    let i2 ← k / ring.DEGREE
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) z i2
    let i3 ← k % ring.DEGREE
    let a1 ← Array.update a i3 x
    let v := index_mut_back a1
    ok (cont (iter1, decoder1, v))

/-- [lattice_vrf::verify::decode]: loop 1:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
@[rust_loop]
def _root_.lattice_vrf.verify.decode_loop1
  (iter : core.ops.range.Range Std.Usize) (decoder : coder.Decoder)
  (z : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (coder.Decoder × (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, decoder1, z1) => verify.decode_loop1.body iter1 decoder1 z1)
    (iter, decoder, z)

/-- [lattice_vrf::verify::decode]:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
def _root_.lattice_vrf.verify.decode
  (key : keys.PublicKey) (body : Array Std.U8 852#usize) :
  Result (expand.Response × (alloc.vec.Vec (Array Std.I32 256#usize)) × Bool)
  := do
  let decoder ← coder.Decoder.new body
  let c := Array.repeat 256#usize 0#i32
  let (decoder1, c1) ←
    verify.decode_loop0 { start := 0#usize, «end» := params.TESTS } decoder c
  let a := Array.repeat 256#usize 0#i32
  let i ← Array.index_usize params.RANKS 0#usize
  let z ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let i1 ← Array.index_usize params.RANKS 0#usize
  let i2 ← i1 * ring.DEGREE
  let (decoder2, z1) ←
    verify.decode_loop1 { start := 0#usize, «end» := i2 } decoder1 z
  let (stretched, decoder3) ←
    expand.stretch.stretch coder.Decoder.Insts.Lattice_vrfExpandStretchCut key
      { c := c1, z := z1 } decoder2
  let b ← coder.Decoder.is_exhausted decoder3
  ok ({ c := c1, z := z1 }, stretched, b)

/-- [lattice_vrf::verify::{lattice_vrf::keys::PublicKey}::verify]:
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
def _root_.lattice_vrf.verify.PublicKey.verify
  (self : keys.PublicKey) (input : Slice Std.U8) (proof : verify.Proof) :
  Result (core.result.Result function.Output error.Error)
  := do
  let (response, stretched, exhausted) ← verify.decode self proof.body
  if exhausted
  then
    let input1 ← function.HashedInput.new self input
    let message ←
      expand.message.first_message self input1 proof.claim response.c stretched
    let c ← expand.message.challenge input1 message
    let b ← expand.message.Challenge.is_answered_by c response.c
    if b
    then
      let a ← claim.Claim.impl.centres proof.claim
      let o ← function.HashedInput.output input1 a
      ok (core.result.Result.Ok o)
    else ok (core.result.Result.Err error.Error.ChallengeMismatch)
  else ok (core.result.Result.Err error.Error.BodyEncoding)

end lattice_vrf
