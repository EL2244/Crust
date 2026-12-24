-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconConstraints
import VrfRust.AsconVrf.Funs.AsconStatement
import VrfRust.AsconVrf.Funs.LeanCrtMod
import VrfRust.AsconVrf.Funs.LeanMod
import VrfRust.AsconVrf.Funs.LeanParams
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

/-- [ascon_vrf::lean::proof::VALUE_BYTES]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[global_simps, irreducible] def _root_.ascon_vrf.lean.proof.VALUE_BYTES : Std.Usize := 40#usize

/-- [ascon_vrf::lean::proof::GARBLED_BYTES]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.proof.GARBLED_BYTES : Result Std.Usize := do
  let i ← lean.MASKS
  let i1 ← lean.crt.PRODUCTS * i
  i1 / 8#usize

/-- [ascon_vrf::lean::proof::COUNTER_BYTES]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.lean.proof.COUNTER_BYTES : Std.Usize := 4#usize

/-- [ascon_vrf::lean::proof::{impl core::clone::Clone for ascon_vrf::lean::proof::Proof}::clone]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.Insts.CoreCloneClone.clone
  (self : lean.proof.Proof) : Result lean.proof.Proof := do
  let p ← lean.params.Params.Insts.CoreCloneClone.clone self.params
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.bytes
  ok { params := p, bytes := v }

/-- Trait implementation: [ascon_vrf::lean::proof::{impl core::clone::Clone for ascon_vrf::lean::proof::Proof}]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.proof.Proof.Insts.CoreCloneClone : core.clone.Clone lean.proof.Proof
  := {
  clone := lean.proof.Proof.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::lean::proof::{impl core::marker::StructuralPartialEq for ascon_vrf::lean::proof::Proof}]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.proof.Proof.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq lean.proof.Proof := {
}

/-- [ascon_vrf::lean::proof::{impl core::cmp::PartialEq<ascon_vrf::lean::proof::Proof> for ascon_vrf::lean::proof::Proof}::eq]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.Insts.CoreCmpPartialEqProof.eq
  (self : lean.proof.Proof) (other : lean.proof.Proof) : Result Bool := do
  let b ←
    lean.params.Params.Insts.CoreCmpPartialEqParams.eq self.params other.params
  if b
  then
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.bytes
      other.bytes
  else ok false

/-- Trait implementation: [ascon_vrf::lean::proof::{impl core::cmp::PartialEq<ascon_vrf::lean::proof::Proof> for ascon_vrf::lean::proof::Proof}]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.proof.Proof.Insts.CoreCmpPartialEqProof : core.cmp.PartialEq
  lean.proof.Proof lean.proof.Proof := {
  eq := lean.proof.Proof.Insts.CoreCmpPartialEqProof.eq
}

/-- [ascon_vrf::lean::proof::{impl core::cmp::Eq for ascon_vrf::lean::proof::Proof}::assert_fields_are_eq]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.Insts.CoreCmpEq.assert_fields_are_eq
  (self : lean.proof.Proof) : Result Unit := do
  ok ()

/-- Trait implementation: [ascon_vrf::lean::proof::{impl core::cmp::Eq for ascon_vrf::lean::proof::Proof}]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.proof.Proof.Insts.CoreCmpEq : core.cmp.Eq lean.proof.Proof := {
  partialEqInst := lean.proof.Proof.Insts.CoreCmpPartialEqProof
  assert_fields_are_eq := lean.proof.Proof.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Layout}::new]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Layout.new
  (params : lean.params.Params) : Result lean.proof.Layout := do
  let i ← lean.params.Params.tree_count params
  let i1 ← ascon.statement.WitnessBits.TAIL_BYTES
  let i2 ← i * i1
  let garbled ← lean.proof.VALUE_BYTES + i2
  let i3 ← lean.proof.GARBLED_BYTES
  let slopes ← garbled + i3
  let i4 ← lean.LINES * primitives.block.Block.BYTES
  let coefficients ← slopes + i4
  let i5 ← ascon.constraints.DEGREE - 1#usize
  let i6 ← i5 * primitives.block.Block.BYTES
  let seeds ← coefficients + i6
  let i7 ← lean.params.Params.challenge_bits params
  let i8 ← i7 * primitives.block.Block.BYTES
  let commitments ← seeds + i8
  let i9 ← lean.params.Params.tree_count params
  let i10 ← lean.params.Params.commitment_bytes params
  let i11 ← i9 * i10
  let challenge ← commitments + i11
  let i12 ← lean.params.Params.challenge_bytes params
  let i13 ← challenge + i12
  ok
    {
      garbled,
      slopes,
      coefficients,
      seeds,
      commitments,
      challenge,
      counter := i13
    }

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::encoded_len]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.encoded_len
  (params : lean.params.Params) : Result Std.Usize := do
  let l ← lean.proof.Layout.new params
  l.counter + lean.proof.COUNTER_BYTES

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::to_bytes]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.to_bytes
  (self : lean.proof.Proof) : Result (alloc.vec.Vec Std.U8) := do
  alloc.vec.CloneVec.clone core.clone.CloneU8 self.bytes

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::challenge]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.challenge
  (self : lean.proof.Proof) : Result (Option lean.params.Challenge) := do
  let l ← lean.proof.Layout.new self.params
  let s := alloc.vec.Vec.deref self.bytes
  let i ← lean.params.Params.challenge_bytes self.params
  let bits ← primitives.bits.load s l.challenge i
  lean.params.Challenge.new self.params bits

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::from_bytes]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.from_bytes
  (params : lean.params.Params) (bytes : Slice Std.U8) :
  Result (core.result.Result lean.proof.Proof error.Error)
  := do
  let expected ← lean.proof.Proof.encoded_len params
  let actual := Slice.len bytes
  if actual != expected
  then ok (core.result.Result.Err (error.Error.Length expected actual))
  else
    let bytes1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
    let o ← lean.proof.Proof.challenge { params, bytes := bytes1 }
    match o with
    | none => ok (core.result.Result.Err error.Error.MalformedChallenge)
    | some _ => ok (core.result.Result.Ok { params, bytes := bytes1 })

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::value]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.value
  (self : lean.proof.Proof) : Result (Array Std.U8 40#usize) := do
  let value := Array.repeat 40#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut value)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.bytes { «end» := lean.proof.VALUE_BYTES }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::first_message]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.first_message
  (self : lean.proof.Proof) : Result (Slice Std.U8) := do
  let l ← lean.proof.Layout.new self.params
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
    self.bytes { «end» := l.slopes }

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::correction]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.correction
  (self : lean.proof.Proof) (tree : Std.Usize) :
  Result ascon.statement.WitnessBits
  := do
  let s := alloc.vec.Vec.deref self.bytes
  let i ← ascon.statement.WitnessBits.TAIL_BYTES
  let i1 ← tree * i
  let i2 ← lean.proof.VALUE_BYTES + i1
  ascon.statement.WitnessBits.load_tail s i2

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::garbled]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.proof.Proof.garbled_loop.body
  (v : alloc.vec.Vec Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (garbled : Array Std.U16 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    312#usize)) (Array Std.U16 312#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done garbled)
  | some pair =>
    let s := alloc.vec.Vec.deref v
    let i ← 3#usize * pair
    let i1 ← start + i
    let bits ← primitives.bits.load s i1 3#usize
    let i2 ← lean.MASKS
    let i3 ← 1#u128 <<< i2
    let i4 ← bits % i3
    let i5 ← 2#usize * pair
    let i6 ← lift (UScalar.cast .U16 i4)
    let garbled1 ← Array.update garbled i5 i6
    let i7 ← lean.MASKS
    let i8 ← bits >>> i7
    let i9 ← 2#usize * pair
    let i10 ← i9 + 1#usize
    let i11 ← lift (UScalar.cast .U16 i8)
    let a ← Array.update garbled1 i10 i11
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::garbled]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.proof.Proof.garbled_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (start : Std.Usize) (garbled : Array Std.U16 312#usize) :
  Result (Array Std.U16 312#usize)
  := do
  loop
    (fun (iter1, garbled1) => lean.proof.Proof.garbled_loop.body v start iter1
      garbled1)
    (iter, garbled)

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::garbled]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.garbled
  (self : lean.proof.Proof) : Result (Array Std.U16 312#usize) := do
  let l ← lean.proof.Layout.new self.params
  let garbled := Array.repeat 312#usize 0#u16
  let i ← lean.crt.PRODUCTS / 2#usize
  lean.proof.Proof.garbled_loop { start := 0#usize, «end» := i } self.bytes
    l.garbled garbled

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::elements]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.proof.Proof.elements_loop.body
  {N : Std.Usize} (self : lean.proof.Proof) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (elements : Array primitives.field.Gf128 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    primitives.field.Gf128 N)) (Array primitives.field.Gf128 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done elements)
  | some i =>
    let s := alloc.vec.Vec.deref self.bytes
    let i1 ← i * primitives.block.Block.BYTES
    let i2 ← start + i1
    let i3 ← primitives.bits.load s i2 primitives.block.Block.BYTES
    let g ← primitives.field.Gf128.new i3
    let a ← Array.update elements i g
    ok (cont (iter1, a))

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::elements]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.proof.Proof.elements_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lean.proof.Proof) (start : Std.Usize)
  (elements : Array primitives.field.Gf128 N) :
  Result (Array primitives.field.Gf128 N)
  := do
  loop
    (fun (iter1, elements1) => lean.proof.Proof.elements_loop.body self start
      iter1 elements1)
    (iter, elements)

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::elements]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.elements
  (N : Std.Usize) (self : lean.proof.Proof) (start : Std.Usize) :
  Result (Array primitives.field.Gf128 N)
  := do
  let g ← primitives.field.Gf128.ZERO
  let elements := Array.repeat N g
  lean.proof.Proof.elements_loop { start := 0#usize, «end» := N } self start
    elements

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::slopes]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.slopes
  (self : lean.proof.Proof) :
  Result (Array primitives.field.Gf128 4#usize)
  := do
  let l ← lean.proof.Layout.new self.params
  lean.proof.Proof.elements 4#usize self l.slopes

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::coefficients]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.coefficients
  (self : lean.proof.Proof) :
  Result (Array primitives.field.Gf128 8#usize)
  := do
  let l ← lean.proof.Layout.new self.params
  lean.proof.Proof.elements 8#usize self l.coefficients

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::seed]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.seed
  (self : lean.proof.Proof) (bit : Std.Usize) :
  Result primitives.backend.chosen.Block
  := do
  let l ← lean.proof.Layout.new self.params
  let s := alloc.vec.Vec.deref self.bytes
  let i ← bit * primitives.block.Block.BYTES
  let i1 ← l.seeds + i
  primitives.block.Block.load s i1 primitives.block.Block.BYTES

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::commitment]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.commitment
  (self : lean.proof.Proof) (tree : Std.Usize) :
  Result (Array primitives.backend.chosen.Block 2#usize)
  := do
  let len ← lean.params.Params.commitment_bytes self.params
  let l ← lean.proof.Layout.new self.params
  let i ← tree * len
  let start ← l.commitments + i
  let s := alloc.vec.Vec.deref self.bytes
  let b ← primitives.block.Block.load s start primitives.block.Block.BYTES
  let s1 := alloc.vec.Vec.deref self.bytes
  let i1 ← start + primitives.block.Block.BYTES
  let i2 ← len - primitives.block.Block.BYTES
  let b1 ← primitives.block.Block.load s1 i1 i2
  ok (Array.make 2#usize [ b, b1 ])

/-- [ascon_vrf::lean::proof::{ascon_vrf::lean::proof::Proof}::counter]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.Proof.counter (self : lean.proof.Proof) : Result Std.U32 := do
  let s := alloc.vec.Vec.deref self.bytes
  let l ← lean.proof.Layout.new self.params
  let i ← primitives.bits.load s l.counter lean.proof.COUNTER_BYTES
  ok (UScalar.cast .U32 i)

/-- [ascon_vrf::lean::proof::store_elements]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.proof.store_elements_loop.body
  (elements : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let g ← Slice.index_usize elements i
    let i1 ← primitives.field.Gf128.bits g
    let bytes1 ← primitives.bits.store bytes i1 primitives.block.Block.BYTES
    ok (cont (iter1, bytes1))

/-- [ascon_vrf::lean::proof::store_elements]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.proof.store_elements_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (elements : Slice primitives.field.Gf128) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => lean.proof.store_elements_loop.body elements iter1
      bytes1)
    (iter, bytes)

/-- [ascon_vrf::lean::proof::store_elements]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.store_elements
  (bytes : alloc.vec.Vec Std.U8) (elements : Slice primitives.field.Gf128) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len elements
  lean.proof.store_elements_loop { start := 0#usize, «end» := i } bytes
    elements

/-- [ascon_vrf::lean::proof::store_garbled]: loop body 0:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_vrf.lean.proof.store_garbled_loop.body
  (garbled : Array Std.U16 312#usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some pair =>
    let i ← 2#usize * pair
    let i1 ← Array.index_usize garbled i
    let low ← lift (UScalar.cast .U128 i1)
    let i2 ← 2#usize * pair
    let i3 ← i2 + 1#usize
    let i4 ← Array.index_usize garbled i3
    let high ← lift (UScalar.cast .U128 i4)
    let i5 ← lean.MASKS
    let i6 ← high <<< i5
    let i7 ← lift (low ||| i6)
    let bytes1 ← primitives.bits.store bytes i7 3#usize
    ok (cont (iter1, bytes1))

/-- [ascon_vrf::lean::proof::store_garbled]: loop 0:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
@[rust_loop]
def _root_.ascon_vrf.lean.proof.store_garbled_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (garbled : Array Std.U16 312#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => lean.proof.store_garbled_loop.body garbled iter1
      bytes1)
    (iter, bytes)

/-- [ascon_vrf::lean::proof::store_garbled]:
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
def _root_.ascon_vrf.lean.proof.store_garbled
  (bytes : alloc.vec.Vec Std.U8) (garbled : Array Std.U16 312#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lean.crt.PRODUCTS / 2#usize
  lean.proof.store_garbled_loop { start := 0#usize, «end» := i } bytes garbled

end ascon_vrf
