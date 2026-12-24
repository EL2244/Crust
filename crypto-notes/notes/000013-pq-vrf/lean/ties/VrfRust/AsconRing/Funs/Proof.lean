-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.Params
import VrfRust.AsconRing.Funs.PrimitivesBits
import VrfRust.AsconRing.Funs.PrimitivesField
import VrfRust.AsconRing.Funs.VoleithChallenge
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::proof::write_correction]: loop body 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.write_correction_loop.body
  (start : Std.Usize) (correction : primitives.bits.Bits 19#usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← start + i
    let i2 ← primitives.bits.Bits.get correction i
    let bytes1 ← primitives.bits.write bytes i1 1#usize i2
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::proof::write_correction]: loop 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.write_correction_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (correction : primitives.bits.Bits 19#usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => proof.write_correction_loop.body start correction
      iter1 bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::proof::write_correction]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.write_correction
  (bytes : Slice Std.U8) (start : Std.Usize)
  (correction : primitives.bits.Bits 19#usize) :
  Result (Slice Std.U8)
  := do
  let i ← params.WITNESS_BITS
  proof.write_correction_loop { start := 0#usize, «end» := i } bytes start
    correction

/-- [ascon_ring_vrf::proof::GARBLED]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.GARBLED : Result Std.Usize := 8#usize * 1644#usize

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::write]: loop body 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.FirstMessage.write_loop0.body
  (self : proof.FirstMessage) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (proof.FirstMessage × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, bytes))
  | some group =>
    let i ← params.WITNESS_BITS
    let i1 ← group * i
    let i2 ← start + i1
    let b ← Array.index_usize self.corrections group
    let bytes1 ← proof.write_correction bytes i2 b
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::write]: loop 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.FirstMessage.write_loop0
  (iter : core.ops.range.Range Std.Usize) (self : proof.FirstMessage)
  (bytes : Slice Std.U8) (start : Std.Usize) :
  Result (proof.FirstMessage × (Slice Std.U8))
  := do
  loop
    (fun (iter1, bytes1) => proof.FirstMessage.write_loop0.body self start
      iter1 bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::write]: loop body 1:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.FirstMessage.write_loop1.body
  (self : proof.FirstMessage) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some e =>
    let i ← proof.GARBLED
    let i1 ← start + i
    let i2 ← params.MASKS
    let i3 ← e * i2
    let i4 ← i1 + i3
    let i5 ← Array.index_usize self.garbled e
    let i6 ← params.MASKS
    let bytes1 ← primitives.bits.write bytes i4 i6 i5
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::write]: loop 1:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.FirstMessage.write_loop1
  (iter : core.ops.range.Range Std.Usize) (self : proof.FirstMessage)
  (bytes : Slice Std.U8) (start : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => proof.FirstMessage.write_loop1.body self start
      iter1 bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::write]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.FirstMessage.write
  (self : proof.FirstMessage) (bytes : Slice Std.U8) (start : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let (self1, bytes1) ←
    proof.FirstMessage.write_loop0 { start := 0#usize, «end» := params.GROUPS }
      self bytes start
  proof.FirstMessage.write_loop1 { start := 0#usize, «end» := params.PRODUCTS }
    self1 bytes1 start

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::to_bytes]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.FirstMessage.to_bytes
  (self : proof.FirstMessage) : Result (Array Std.U8 2112#usize) := do
  let bytes := Array.repeat 2112#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← proof.FirstMessage.write self s 0#usize
  ok (to_slice_mut_back s1)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::Proof}::BYTES]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.proof.Proof.BYTES : Std.Usize := 4428#usize

/-- [ascon_ring_vrf::proof::write_elements]: loop body 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.write_elements_loop.body
  (start : Std.Usize) (elements : Slice primitives.field.Gf128)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← 128#usize * i
    let i2 ← start + i1
    let g ← Slice.index_usize elements i
    let bytes1 ← primitives.bits.write_block bytes i2 g
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::proof::write_elements]: loop 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.write_elements_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (elements : Slice primitives.field.Gf128) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => proof.write_elements_loop.body start elements iter1
      bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::proof::write_elements]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.write_elements
  (bytes : Slice Std.U8) (start : Std.Usize)
  (elements : Slice primitives.field.Gf128) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len elements
  proof.write_elements_loop { start := 0#usize, «end» := i } bytes start
    elements

/-- [ascon_ring_vrf::proof::CHALLENGE]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.CHALLENGE : Result Std.Usize := 8#usize * 4408#usize

/-- [ascon_ring_vrf::proof::COMMITMENTS]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.COMMITMENTS : Result Std.Usize := 8#usize * 4056#usize

/-- [ascon_ring_vrf::proof::SEEDS]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.SEEDS : Result Std.Usize := 8#usize * 2360#usize

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::write]: loop body 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.Opening.write_loop0.body
  (v : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← 128#usize * i
    let i2 ← proof.SEEDS
    let i3 ← i2 + i1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i
    let bytes1 ← primitives.bits.write_block bytes i3 i4
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::write]: loop 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.Opening.write_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U128)
  (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => proof.Opening.write_loop0.body v iter1 bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::write]: loop body 1:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.Opening.write_loop1.body
  (a : Array (Array Std.U64 4#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some group =>
    let commitment ← Array.index_usize a group
    let i ← 256#usize * group
    let i1 ← proof.COMMITMENTS
    let i2 ← i1 + i
    let s ← lift (Array.to_slice commitment)
    let bytes1 ← primitives.bits.write_words bytes i2 s
    ok (cont (iter1, bytes1))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::write]: loop 1:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.Opening.write_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 11#usize) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => proof.Opening.write_loop1.body a iter1 bytes1)
    (iter, bytes)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::write]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.Opening.write
  (self : voleith.tree.Opening) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := alloc.vec.Vec.len self.seeds
  let bytes1 ←
    proof.Opening.write_loop0 { start := 0#usize, «end» := i } self.seeds bytes
  let bytes2 ←
    proof.Opening.write_loop1 { start := 0#usize, «end» := params.GROUPS }
      self.hidden_commitments bytes1
  let i1 ← voleith.challenge.Challenge.bits self.challenge
  let i2 ← proof.CHALLENGE
  primitives.bits.write_block bytes2 i2 i1

/-- [ascon_ring_vrf::proof::COUNTER]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.COUNTER : Result Std.Usize := 8#usize * 4424#usize

/-- [ascon_ring_vrf::proof::POLYNOMIAL]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.POLYNOMIAL : Result Std.Usize := 8#usize * 2232#usize

/-- [ascon_ring_vrf::proof::ALPHA]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.ALPHA : Result Std.Usize := 8#usize * 2168#usize

/-- [ascon_ring_vrf::proof::FIRST_MESSAGE]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.FIRST_MESSAGE : Result Std.Usize := 8#usize * 56#usize

/-- [ascon_ring_vrf::proof::SALT]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.ascon_ring_vrf.proof.SALT : Result Std.Usize := 8#usize * 40#usize

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::Proof}::to_bytes]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.Proof.to_bytes
  (self : proof.Proof) : Result (Array Std.U8 4428#usize) := do
  let bytes := Array.repeat 4428#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← lift (Array.to_slice self.value)
  let s2 ← primitives.bits.write_words s 0#usize s1
  let bytes1 := to_slice_mut_back s2
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut bytes1)
  let i ← proof.SALT
  let s4 ← primitives.bits.write_block s3 i self.salt
  let bytes2 := to_slice_mut_back1 s4
  let (s5, to_slice_mut_back2) ← lift (Array.to_slice_mut bytes2)
  let i1 ← proof.FIRST_MESSAGE
  let s6 ← proof.FirstMessage.write self.first_message s5 i1
  let bytes3 := to_slice_mut_back2 s6
  let (s7, to_slice_mut_back3) ← lift (Array.to_slice_mut bytes3)
  let s8 ← lift (Array.to_slice self.alpha)
  let i2 ← proof.ALPHA
  let s9 ← proof.write_elements s7 i2 s8
  let bytes4 := to_slice_mut_back3 s9
  let (s10, to_slice_mut_back4) ← lift (Array.to_slice_mut bytes4)
  let s11 ← lift (Array.to_slice self.polynomial)
  let i3 ← proof.POLYNOMIAL
  let s12 ← proof.write_elements s10 i3 s11
  let bytes5 := to_slice_mut_back4 s12
  let (s13, to_slice_mut_back5) ← lift (Array.to_slice_mut bytes5)
  let s14 ← proof.Opening.write self.opening s13
  let bytes6 := to_slice_mut_back5 s14
  let (s15, to_slice_mut_back6) ← lift (Array.to_slice_mut bytes6)
  let i4 ← lift (UScalar.cast .U64 self.counter)
  let i5 ← proof.COUNTER
  let s16 ← primitives.bits.write s15 i5 32#usize i4
  ok (to_slice_mut_back6 s16)

/-- [ascon_ring_vrf::proof::read_elements]: loop body 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.read_elements_loop.body
  {N : Std.Usize} (bytes : Slice Std.U8) (start : Std.Usize)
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
    let i1 ← 128#usize * i
    let i2 ← start + i1
    let i3 ← primitives.bits.read_block bytes i2
    let a ← Array.update elements i i3
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::proof::read_elements]: loop 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.read_elements_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) (start : Std.Usize)
  (elements : Array primitives.field.Gf128 N) :
  Result (Array primitives.field.Gf128 N)
  := do
  loop
    (fun (iter1, elements1) => proof.read_elements_loop.body bytes start iter1
      elements1)
    (iter, elements)

/-- [ascon_ring_vrf::proof::read_elements]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.read_elements
  (N : Std.Usize) (bytes : Slice Std.U8) (start : Std.Usize) :
  Result (Array primitives.field.Gf128 N)
  := do
  let elements := Array.repeat N primitives.field.Gf128.ZERO
  proof.read_elements_loop { start := 0#usize, «end» := N } bytes start
    elements

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::read]: loop body 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.Opening.read_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (unused : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unused)
  | some i =>
    let i1 ← 128#usize * i
    let i2 ← proof.SEEDS
    let i3 ← i2 + i1
    let i4 ← primitives.bits.read_block bytes i3
    let unused1 ← lift (unused ||| i4)
    ok (cont (iter1, unused1))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::read]: loop 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.Opening.read_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (unused : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, unused1) => proof.Opening.read_loop0.body bytes iter1 unused1)
    (iter, unused)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::read]: loop body 1:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.Opening.read_loop1.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (seeds : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some i =>
    let i1 ← 128#usize * i
    let i2 ← proof.SEEDS
    let i3 ← i2 + i1
    let i4 ← primitives.bits.read_block bytes i3
    let seeds1 ← alloc.vec.Vec.push seeds i4
    ok (cont (iter1, seeds1))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::read]: loop 1:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.Opening.read_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (seeds : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, seeds1) => proof.Opening.read_loop1.body bytes iter1 seeds1)
    (iter, seeds)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::read]: loop body 2:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.Opening.read_loop2.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (hidden_commitments : Array (Array Std.U64 4#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 11#usize)) (Array (Array Std.U64 4#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hidden_commitments)
  | some group =>
    let i ← 256#usize * group
    let i1 ← proof.COMMITMENTS
    let i2 ← i1 + i
    let a ← primitives.bits.read_words 4#usize bytes i2
    let a1 ← Array.update hidden_commitments group a
    ok (cont (iter1, a1))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::read]: loop 2:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.Opening.read_loop2
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (hidden_commitments : Array (Array Std.U64 4#usize) 11#usize) :
  Result (Array (Array Std.U64 4#usize) 11#usize)
  := do
  loop
    (fun (iter1, hidden_commitments1) => proof.Opening.read_loop2.body bytes
      iter1 hidden_commitments1)
    (iter, hidden_commitments)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::voleith::tree::Opening}::read]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.Opening.read
  (bytes : Slice Std.U8) :
  Result (core.result.Result voleith.tree.Opening error.Error)
  := do
  let i ← proof.CHALLENGE
  let i1 ← primitives.bits.read_block bytes i
  let o ← voleith.challenge.Challenge.new i1
  match o with
  | none => ok (core.result.Result.Err error.Error.MalformedProof)
  | some challenge =>
    let v ← voleith.challenge.Challenge.opened_nodes challenge
    let used := alloc.vec.Vec.len v
    let unused ←
      proof.Opening.read_loop0
        { start := used, «end» := params.MAX_OPENED_SEEDS } bytes 0#u128
    if unused != 0#u128
    then ok (core.result.Result.Err error.Error.MalformedProof)
    else
      let seeds := alloc.vec.Vec.with_capacity Std.U128 used
      let seeds1 ←
        proof.Opening.read_loop1 { start := 0#usize, «end» := used } bytes
          seeds
      let a := Array.repeat 4#usize 0#u64
      let hidden_commitments := Array.repeat 11#usize a
      let hidden_commitments1 ←
        proof.Opening.read_loop2 { start := 0#usize, «end» := params.GROUPS }
          bytes hidden_commitments
      ok (core.result.Result.Ok
        { challenge, seeds := seeds1, hidden_commitments := hidden_commitments1
        })

/-- [ascon_ring_vrf::proof::read_correction]: loop body 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.read_correction_loop.body
  (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (correction : primitives.bits.Bits 19#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (primitives.bits.Bits
    19#usize)) (primitives.bits.Bits 19#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done correction)
  | some i =>
    let i1 ← start + i
    let i2 ← primitives.bits.read bytes i1 1#usize
    let correction1 ← primitives.bits.Bits.put correction i 1#usize i2
    ok (cont (iter1, correction1))

/-- [ascon_ring_vrf::proof::read_correction]: loop 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.read_correction_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (correction : primitives.bits.Bits 19#usize) :
  Result (primitives.bits.Bits 19#usize)
  := do
  loop
    (fun (iter1, correction1) => proof.read_correction_loop.body bytes start
      iter1 correction1)
    (iter, correction)

/-- [ascon_ring_vrf::proof::read_correction]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.read_correction
  (bytes : Slice Std.U8) (start : Std.Usize) :
  Result (primitives.bits.Bits 19#usize)
  := do
  let correction ← primitives.bits.Bits.zero 19#usize
  let i ← params.WITNESS_BITS
  proof.read_correction_loop { start := 0#usize, «end» := i } bytes start
    correction

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::read]: loop body 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.FirstMessage.read_loop0.body
  (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (corrections : Array (primitives.bits.Bits 19#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (primitives.bits.Bits 19#usize) 11#usize)) (Array (primitives.bits.Bits
    19#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done corrections)
  | some group =>
    let i ← params.WITNESS_BITS
    let i1 ← group * i
    let i2 ← start + i1
    let b ← proof.read_correction bytes i2
    let a ← Array.update corrections group b
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::read]: loop 0:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.FirstMessage.read_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize)
  (corrections : Array (primitives.bits.Bits 19#usize) 11#usize) :
  Result (Array (primitives.bits.Bits 19#usize) 11#usize)
  := do
  loop
    (fun (iter1, corrections1) => proof.FirstMessage.read_loop0.body bytes
      start iter1 corrections1)
    (iter, corrections)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::read]: loop body 1:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop_body]
def _root_.ascon_ring_vrf.proof.FirstMessage.read_loop1.body
  (bytes : Slice Std.U8) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (garbled : Array Std.U64 312#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    312#usize)) (Array Std.U64 312#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done garbled)
  | some e =>
    let i ← proof.GARBLED
    let i1 ← start + i
    let i2 ← params.MASKS
    let i3 ← e * i2
    let i4 ← i1 + i3
    let i5 ← params.MASKS
    let i6 ← primitives.bits.read bytes i4 i5
    let a ← Array.update garbled e i6
    ok (cont (iter1, a))

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::read]: loop 1:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
@[rust_loop]
def _root_.ascon_ring_vrf.proof.FirstMessage.read_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (start : Std.Usize) (garbled : Array Std.U64 312#usize) :
  Result (Array Std.U64 312#usize)
  := do
  loop
    (fun (iter1, garbled1) => proof.FirstMessage.read_loop1.body bytes start
      iter1 garbled1)
    (iter, garbled)

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::FirstMessage}::read]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.FirstMessage.read
  (bytes : Slice Std.U8) (start : Std.Usize) :
  Result (core.result.Result proof.FirstMessage error.Error)
  := do
  let i ← params.WITNESS_BITS
  let «end» ← params.GROUPS * i
  let i1 ← start + «end»
  let i2 ← proof.GARBLED
  let i3 ← i2 - «end»
  let i4 ← primitives.bits.read bytes i1 i3
  if i4 != 0#u64
  then ok (core.result.Result.Err error.Error.MalformedProof)
  else
    let b ← primitives.bits.Bits.zero 19#usize
    let corrections := Array.repeat 11#usize b
    let corrections1 ←
      proof.FirstMessage.read_loop0
        { start := 0#usize, «end» := params.GROUPS } bytes start corrections
    let garbled := Array.repeat 312#usize 0#u64
    let garbled1 ←
      proof.FirstMessage.read_loop1
        { start := 0#usize, «end» := params.PRODUCTS } bytes start garbled
    ok (core.result.Result.Ok
      { corrections := corrections1, garbled := garbled1 })

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::Proof}::from_bytes]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.Proof.from_bytes
  (bytes : Slice Std.U8) :
  Result (core.result.Result proof.Proof error.Error)
  := do
  let i := Slice.len bytes
  if i != proof.Proof.BYTES
  then
    let i1 := Slice.len bytes
    ok (core.result.Result.Err (error.Error.ProofLength i1))
  else
    let i1 ← proof.FIRST_MESSAGE
    let r ← proof.FirstMessage.read bytes i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← proof.Opening.read bytes
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← primitives.bits.read_words 5#usize bytes 0#usize
        let i2 ← proof.SALT
        let i3 ← primitives.bits.read_block bytes i2
        let i4 ← proof.ALPHA
        let a1 ← proof.read_elements 4#usize bytes i4
        let i5 ← proof.POLYNOMIAL
        let a2 ← proof.read_elements 8#usize bytes i5
        let i6 ← proof.COUNTER
        let i7 ← primitives.bits.read bytes i6 32#usize
        let i8 ← lift (UScalar.cast .U32 i7)
        ok (core.result.Result.Ok
          {
            value := a,
            salt := i3,
            first_message := val,
            alpha := a1,
            polynomial := a2,
            opening := val1,
            counter := i8
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          proof.Proof (core.convert.FromSame error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        proof.Proof (core.convert.FromSame error.Error) residual

end ascon_ring_vrf
