-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.AsconConstraints
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.Keys
import VrfRust.Rotatable.Funs.Rng
import VrfRust.Rotatable.Funs.VoleMod
import VrfRust.Rotatable.Funs.VoleProof
import VrfRust.Rotatable.Funs.VoleRing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::direct::{impl core::clone::Clone for rotatable_vrf::direct::KeyProof}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.KeyProof.Insts.CoreCloneClone.clone
  (self : direct.KeyProof) : Result direct.KeyProof := do
  let p ← vole.proof.Proof.Insts.CoreCloneClone.clone self
  ok p

/-- Trait implementation: [rotatable_vrf::direct::{impl core::clone::Clone for rotatable_vrf::direct::KeyProof}]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[reducible]
def _root_.rotatable_vrf.direct.KeyProof.Insts.CoreCloneClone : core.clone.Clone direct.KeyProof
  := {
  clone := direct.KeyProof.Insts.CoreCloneClone.clone
}

/-- [rotatable_vrf::direct::shape]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.shape
  (size : ascon.KeySize) (labels : Std.Usize) : Result vole.proof.Shape := do
  let i ← keys.key_witness_bits size
  let i1 ← labels * ascon.constraints.MIDPOINT_BITS
  let i2 ← i + i1
  ok { witness_bits := i2, pads := 0#usize }

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::KeyProof}::from_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.KeyProof.from_bytes
  (size : ascon.KeySize) (bytes : Slice Std.U8) :
  Result (core.result.Result direct.KeyProof error.Error)
  := do
  let s ← direct.shape size 0#usize
  let r ← vole.proof.Proof.from_bytes s bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      direct.KeyProof (core.convert.FromSame error.Error) residual

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::KeyProof}::to_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.KeyProof.to_bytes
  (self : direct.KeyProof) : Result (alloc.vec.Vec Std.U8) := do
  vole.proof.Proof.to_bytes self

/-- [rotatable_vrf::direct::{impl core::clone::Clone for rotatable_vrf::direct::DirectProof}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.DirectProof.Insts.CoreCloneClone.clone
  (self : direct.DirectProof) : Result direct.DirectProof := do
  let v ← alloc.vec.CloneVec.clone keys.Label.Insts.CoreCloneClone self.labels
  let p ← vole.proof.Proof.Insts.CoreCloneClone.clone self.proof
  ok { labels := v, proof := p }

/-- Trait implementation: [rotatable_vrf::direct::{impl core::clone::Clone for rotatable_vrf::direct::DirectProof}]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[reducible]
def _root_.rotatable_vrf.direct.DirectProof.Insts.CoreCloneClone : core.clone.Clone
  direct.DirectProof := {
  clone := direct.DirectProof.Insts.CoreCloneClone.clone
}

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::DirectProof}::MAX_LABELS]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.direct.DirectProof.MAX_LABELS : Std.Usize := 65536#usize

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::DirectProof}::from_bytes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.direct.DirectProof.from_bytes_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (labels : alloc.vec.Vec keys.Label) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keys.Label)) (alloc.vec.Vec keys.Label))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done labels)
  | some i =>
    let i1 ← i * keys.Label.BYTES
    let a ← bits.take 40#usize bytes i1
    let labels1 ← alloc.vec.Vec.push labels a
    ok (cont (iter1, labels1))

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::DirectProof}::from_bytes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.direct.DirectProof.from_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (labels : alloc.vec.Vec keys.Label) :
  Result (alloc.vec.Vec keys.Label)
  := do
  loop
    (fun (iter1, labels1) => direct.DirectProof.from_bytes_loop.body bytes
      iter1 labels1)
    (iter, labels)

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::DirectProof}::from_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.DirectProof.from_bytes
  (size : ascon.KeySize) (bytes : Slice Std.U8) :
  Result (core.result.Result direct.DirectProof error.Error)
  := do
  let s ← direct.shape size 0#usize
  let base ← vole.proof.Shape.proof_bytes s
  let s1 ← direct.shape size 1#usize
  let i ← vole.proof.Shape.proof_bytes s1
  let i1 ← keys.Label.BYTES + i
  let per_label ← i1 - base
  let i2 := Slice.len bytes
  let i3 ← lift (core.num.Usize.saturating_sub i2 base)
  let count ← i3 / per_label
  if count > direct.DirectProof.MAX_LABELS
  then ok (core.result.Result.Err error.Error.BadLength)
  else
    let s2 ← direct.shape size count
    let i4 ← count * keys.Label.BYTES
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := i4 }
    let r ← vole.proof.Proof.from_bytes s2 s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let labels := alloc.vec.Vec.with_capacity keys.Label count
      let labels1 ←
        direct.DirectProof.from_bytes_loop { start := 0#usize, «end» := count }
          bytes labels
      ok (core.result.Result.Ok { labels := labels1, proof := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        direct.DirectProof (core.convert.FromSame error.Error) residual

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::DirectProof}::to_bytes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.direct.DirectProof.to_bytes_loop.body
  (v : alloc.vec.Vec keys.Label) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keys.Label) v
        i
    let s ← lift (Array.to_slice l)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::DirectProof}::to_bytes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.direct.DirectProof.to_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keys.Label)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => direct.DirectProof.to_bytes_loop.body v iter1
      bytes1)
    (iter, bytes)

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::DirectProof}::to_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.DirectProof.to_bytes
  (self : direct.DirectProof) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.labels
  let bytes ←
    direct.DirectProof.to_bytes_loop { start := 0#usize, «end» := i }
      self.labels (alloc.vec.Vec.new Std.U8)
  let v ← vole.proof.Proof.to_bytes self.proof
  let s := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s

/-- [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Knowledge<'_0>}::constraints]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Knowledge.Insts.Rotatable_vrfVoleRelation.constraints
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : direct.Knowledge)
  (witness : Slice R) (_messages : vole.channel.Receiver R) :
  Result ((alloc.vec.Vec R) × (vole.channel.Receiver R))
  := do
  let constraints ←
    keys.PublicKey.check_opening voleringRingInst self.key witness
      (alloc.vec.Vec.new R)
  ok (constraints, _messages)

/-- [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Knowledge<'_0>}::first_hash]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Knowledge.Insts.Rotatable_vrfVoleRelation.first_hash
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : direct.Knowledge)
  (first : vole.proof.First) :
  Result (Array Std.U8 32#usize)
  := do
  let a := self.key.image
  hash.first_of_key self.key.seed a first

/-- [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Knowledge<'_0>}::shape]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Knowledge.Insts.Rotatable_vrfVoleRelation.shape
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : direct.Knowledge) :
  Result vole.proof.Shape
  := do
  let ks ← keys.PublicKey.key_size self.key
  direct.shape ks 0#usize

/-- Trait implementation: [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Knowledge<'_0>}]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[reducible]
def _root_.rotatable_vrf.direct.Knowledge.Insts.Rotatable_vrfVoleRelation {R : Type}
  (voleringRingInst : vole.ring.Ring R) : vole.Relation direct.Knowledge R := {
  shape := direct.Knowledge.Insts.Rotatable_vrfVoleRelation.shape
    voleringRingInst
  first_hash := direct.Knowledge.Insts.Rotatable_vrfVoleRelation.first_hash
    voleringRingInst
  constraints := direct.Knowledge.Insts.Rotatable_vrfVoleRelation.constraints
    voleringRingInst
}

/-- [rotatable_vrf::direct::{rotatable_vrf::keys::SecretKey}::prove_knowledge]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.SecretKey.prove_knowledge
  {G : Type} (rngCryptoRngInst : rng.CryptoRng G) (self : keys.SecretKey)
  (rng1 : G) :
  Result ((core.result.Result direct.KeyProof error.Error) × G)
  := do
  let key ← keys.SecretKey.public_key self
  let ks ← keys.PublicKey.key_size key
  let shape ← direct.shape ks 0#usize
  let i ← vole.coin_count shape
  let (r, rng2) ← rng.numbers rngCryptoRngInst rng1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let witness ← bits.zeros shape.witness_bits
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut witness)
    let s1 ← keys.SecretKey.put_witness self s 0#usize
    let witness1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref witness1
    let s3 := alloc.vec.Vec.deref val
    let r1 ←
      vole.prove (direct.Knowledge.Insts.Rotatable_vrfVoleRelation
        vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing) { key } s2 s3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok val1, rng2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          direct.KeyProof (core.convert.FromSame error.Error) residual
      ok (r2, rng2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        direct.KeyProof (core.convert.FromSame error.Error) residual
    ok (r1, rng2)

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::Lookup}::call]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Lookup.call
  (self : direct.Lookup) (i : Std.Usize) :
  Result (field.gf320.Gf320 × field.gf320.Gf320)
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
      Std.U64 5#usize) 2#usize)) self.pairs i
  let a1 ← Array.index_usize a 0#usize
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
      Std.U64 5#usize) 2#usize)) self.pairs i
  let a3 ← Array.index_usize a2 1#usize
  let p ← keys.PublicKey.parity self.key
  match p with
  | keys.Parity.Even => ok (a1, a3)
  | keys.Parity.Odd => ok (a3, a1)

/-- [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Lookup}::constraints]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints_loop.body
  {R : Type} (voleringRingInst : vole.ring.Ring R) (pk : keys.PublicKey)
  (v : alloc.vec.Vec (Array (Array Std.U64 5#usize) 2#usize))
  (witness : Slice R) (size : ascon.KeySize) (lifted : Slice R)
  (iter : core.ops.range.Range Std.Usize) (constraints : alloc.vec.Vec R) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec R))
    (alloc.vec.Vec R))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constraints)
  | some i =>
    let (input, output) ← direct.Lookup.call { key := pk, pairs := v } i
    let i1 ← keys.key_witness_bits size
    let i2 ← i * ascon.constraints.MIDPOINT_BITS
    let start ← i1 + i2
    let i3 ← start + ascon.constraints.MIDPOINT_BITS
    let midpoint ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        R) witness { start, «end» := i3 }
    let constraints1 ←
      ascon.constraints.check_call voleringRingInst size lifted input output
        midpoint constraints
    ok (cont (iter1, constraints1))

/-- [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Lookup}::constraints]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints_loop
  {R : Type} (voleringRingInst : vole.ring.Ring R)
  (iter : core.ops.range.Range Std.Usize) (pk : keys.PublicKey)
  (v : alloc.vec.Vec (Array (Array Std.U64 5#usize) 2#usize))
  (witness : Slice R) (size : ascon.KeySize) (constraints : alloc.vec.Vec R)
  (lifted : Slice R) :
  Result (alloc.vec.Vec R)
  := do
  loop
    (fun (iter1, constraints1) =>
      direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints_loop.body
      voleringRingInst pk v witness size lifted iter1 constraints1)
    (iter, constraints)

/-- [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Lookup}::constraints]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : direct.Lookup)
  (witness : Slice R) (_messages : vole.channel.Receiver R) :
  Result ((alloc.vec.Vec R) × (vole.channel.Receiver R))
  := do
  let size ← keys.PublicKey.key_size self.key
  let i ← keys.key_witness_bits size
  let opening ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) witness { «end» := i }
  let constraints ←
    keys.PublicKey.check_opening voleringRingInst self.key opening
      (alloc.vec.Vec.new R)
  let i1 ← ascon.constraints.lifted_key_bits size
  let lifted ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) witness { «end» := i1 }
  let i2 := alloc.vec.Vec.len self.pairs
  let constraints1 ←
    direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints_loop
      voleringRingInst { start := 0#usize, «end» := i2 } self.key self.pairs
      witness size constraints lifted
  ok (constraints1, _messages)

/-- [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Lookup}::first_hash]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Lookup.Insts.Rotatable_vrfVoleRelation.first_hash
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : direct.Lookup)
  (first : vole.proof.First) :
  Result (Array Std.U8 32#usize)
  := do
  let a := self.key.image
  let s := alloc.vec.Vec.deref self.pairs
  hash.first_of_lookup self.key.seed a s first

/-- [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Lookup}::shape]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Lookup.Insts.Rotatable_vrfVoleRelation.shape
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : direct.Lookup) :
  Result vole.proof.Shape
  := do
  let ks ← keys.PublicKey.key_size self.key
  let i := alloc.vec.Vec.len self.pairs
  direct.shape ks i

/-- Trait implementation: [rotatable_vrf::direct::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::direct::Lookup}]
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[reducible]
def _root_.rotatable_vrf.direct.Lookup.Insts.Rotatable_vrfVoleRelation {R : Type} (voleringRingInst
  : vole.ring.Ring R) : vole.Relation direct.Lookup R := {
  shape := direct.Lookup.Insts.Rotatable_vrfVoleRelation.shape voleringRingInst
  first_hash := direct.Lookup.Insts.Rotatable_vrfVoleRelation.first_hash
    voleringRingInst
  constraints := direct.Lookup.Insts.Rotatable_vrfVoleRelation.constraints
    voleringRingInst
}

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::Lookup}::witness]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.direct.Lookup.witness_loop.body
  (pk : keys.PublicKey)
  (v : alloc.vec.Vec (Array (Array Std.U64 5#usize) 2#usize))
  (secret : keys.SecretKey) (size : ascon.KeySize)
  (iter : core.ops.range.Range Std.Usize) (witness : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done witness)
  | some i =>
    let (input, _) ← direct.Lookup.call { key := pk, pairs := v } i
    let i1 ← keys.key_witness_bits size
    let i2 ← i * ascon.constraints.MIDPOINT_BITS
    let start ← i1 + i2
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut witness)
    let s1 ← ascon.constraints.Key.put_midpoint secret.key s start input
    let witness1 := deref_mut_back s1
    ok (cont (iter1, witness1))

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::Lookup}::witness]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.direct.Lookup.witness_loop
  (iter : core.ops.range.Range Std.Usize) (pk : keys.PublicKey)
  (v : alloc.vec.Vec (Array (Array Std.U64 5#usize) 2#usize))
  (secret : keys.SecretKey) (size : ascon.KeySize)
  (witness : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, witness1) => direct.Lookup.witness_loop.body pk v secret size
      iter1 witness1)
    (iter, witness)

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::Lookup}::witness]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Lookup.witness
  (self : direct.Lookup) (secret : keys.SecretKey) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let size ← keys.PublicKey.key_size self.key
  let i := alloc.vec.Vec.len self.pairs
  let s ← direct.shape size i
  let witness ← bits.zeros s.witness_bits
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut witness)
  let s2 ← keys.SecretKey.put_witness secret s1 0#usize
  let i1 := alloc.vec.Vec.len self.pairs
  let witness1 := deref_mut_back s2
  direct.Lookup.witness_loop { start := 0#usize, «end» := i1 } self.key
    self.pairs secret size witness1

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::Lookup}::new]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.direct.Lookup.new_loop.body
  {T : Type} (coreconvertAsRefTSliceU8Inst : core.convert.AsRef T (Slice
  Std.U8)) (key : keys.PublicKey) (inputs : Slice T)
  (labels : Slice keys.Label) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array (Array Std.U64 5#usize) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U64 5#usize) 2#usize))) (alloc.vec.Vec (Array (Array Std.U64
    5#usize) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i =>
    let t ← Slice.index_usize inputs i
    let s ← coreconvertAsRefTSliceU8Inst.as_ref t
    let g ← keys.PublicKey.point key s
    let l ← Slice.index_usize labels i
    let g1 ← keys.Label.element l
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ g, g1 ] : Array (Array
        Std.U64 5#usize) 2#usize)
    ok (cont (iter1, pairs1))

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::Lookup}::new]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.direct.Lookup.new_loop
  {T : Type} (coreconvertAsRefTSliceU8Inst : core.convert.AsRef T (Slice
  Std.U8)) (iter : core.ops.range.Range Std.Usize) (key : keys.PublicKey)
  (inputs : Slice T) (labels : Slice keys.Label)
  (pairs : alloc.vec.Vec (Array (Array Std.U64 5#usize) 2#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.U64 5#usize) 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => direct.Lookup.new_loop.body
      coreconvertAsRefTSliceU8Inst key inputs labels iter1 pairs1)
    (iter, pairs)

/-- [rotatable_vrf::direct::{rotatable_vrf::direct::Lookup}::new]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.Lookup.new
  {T : Type} (coreconvertAsRefTSliceU8Inst : core.convert.AsRef T (Slice
  Std.U8)) (key : keys.PublicKey) (inputs : Slice T)
  (labels : Slice keys.Label) :
  Result direct.Lookup
  := do
  let i := Slice.len inputs
  let pairs :=
    alloc.vec.Vec.with_capacity (Array (Array Std.U64 5#usize) 2#usize) i
  let i1 := Slice.len inputs
  let pairs1 ←
    direct.Lookup.new_loop coreconvertAsRefTSliceU8Inst
      { start := 0#usize, «end» := i1 } key inputs labels pairs
  let key1 ← keys.PublicKey.copied key
  ok { key := key1, pairs := pairs1 }

/-- [rotatable_vrf::direct::{rotatable_vrf::keys::SecretKey}::prove]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.direct.SecretKey.prove_loop.body
  {T : Type} (coreconvertAsRefTSliceU8Inst : core.convert.AsRef T (Slice
  Std.U8)) (self : keys.SecretKey) (inputs : Slice T) (key : keys.PublicKey)
  (iter : core.ops.range.Range Std.Usize) (labels : alloc.vec.Vec keys.Label) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keys.Label)) (alloc.vec.Vec keys.Label))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done labels)
  | some i =>
    let t ← Slice.index_usize inputs i
    let s ← coreconvertAsRefTSliceU8Inst.as_ref t
    let g ← keys.PublicKey.point key s
    let l ← keys.SecretKey.label_of_point self g
    let labels1 ← alloc.vec.Vec.push labels l
    ok (cont (iter1, labels1))

/-- [rotatable_vrf::direct::{rotatable_vrf::keys::SecretKey}::prove]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.direct.SecretKey.prove_loop
  {T : Type} (coreconvertAsRefTSliceU8Inst : core.convert.AsRef T (Slice
  Std.U8)) (iter : core.ops.range.Range Std.Usize) (self : keys.SecretKey)
  (inputs : Slice T) (key : keys.PublicKey) (labels : alloc.vec.Vec keys.Label)
  :
  Result (alloc.vec.Vec keys.Label)
  := do
  loop
    (fun (iter1, labels1) => direct.SecretKey.prove_loop.body
      coreconvertAsRefTSliceU8Inst self inputs key iter1 labels1)
    (iter, labels)

/-- [rotatable_vrf::direct::{rotatable_vrf::keys::SecretKey}::prove]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.SecretKey.prove
  {T : Type} {G : Type} (coreconvertAsRefTSliceU8Inst : core.convert.AsRef T
  (Slice Std.U8)) (rngCryptoRngInst : rng.CryptoRng G) (self : keys.SecretKey)
  (inputs : Slice T) (rng1 : G) :
  Result ((core.result.Result direct.DirectProof error.Error) × G)
  := do
  let i := Slice.len inputs
  if i > direct.DirectProof.MAX_LABELS
  then ok (core.result.Result.Err error.Error.TooManyInputs, rng1)
  else
    let key ← keys.SecretKey.public_key self
    let ks ← keys.PublicKey.key_size key
    let i1 := Slice.len inputs
    let s ← direct.shape ks i1
    let i2 ← vole.coin_count s
    let (r, rng2) ← rng.numbers rngCryptoRngInst rng1 i2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 := Slice.len inputs
      let labels := alloc.vec.Vec.with_capacity keys.Label i3
      let i4 := Slice.len inputs
      let labels1 ←
        direct.SecretKey.prove_loop coreconvertAsRefTSliceU8Inst
          { start := 0#usize, «end» := i4 } self inputs key labels
      let s1 := alloc.vec.Vec.deref labels1
      let relation ←
        direct.Lookup.new coreconvertAsRefTSliceU8Inst key inputs s1
      let v ← direct.Lookup.witness relation self
      let s2 := alloc.vec.Vec.deref v
      let s3 := alloc.vec.Vec.deref val
      let r1 ←
        vole.prove (direct.Lookup.Insts.Rotatable_vrfVoleRelation
          vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing) relation s2 s3
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok { labels := labels1, proof := val1 }, rng2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            direct.DirectProof (core.convert.FromSame error.Error) residual
        ok (r2, rng2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          direct.DirectProof (core.convert.FromSame error.Error) residual
      ok (r1, rng2)

/-- [rotatable_vrf::direct::{rotatable_vrf::keys::PublicKey}::verify_knowledge]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.PublicKey.verify_knowledge
  (self : keys.PublicKey) (proof : direct.KeyProof) :
  Result (core.result.Result Unit error.Error)
  := do
  vole.verify (direct.Knowledge.Insts.Rotatable_vrfVoleRelation
    arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing) { key := self } proof

/-- [rotatable_vrf::direct::{rotatable_vrf::keys::PublicKey}::verify]:
    Source: 'designs/d-sys-transparency/rust/src/direct.rs' -/
def _root_.rotatable_vrf.direct.PublicKey.verify
  {T : Type} (coreconvertAsRefTSliceU8Inst : core.convert.AsRef T (Slice
  Std.U8)) (self : keys.PublicKey) (inputs : Slice T)
  (proof : direct.DirectProof) :
  Result (core.result.Result (Slice keys.Label) error.Error)
  := do
  let i := Slice.len inputs
  let i1 := alloc.vec.Vec.len proof.labels
  if i != i1
  then ok (core.result.Result.Err error.Error.InvalidProof)
  else
    let s := alloc.vec.Vec.deref proof.labels
    let l ← direct.Lookup.new coreconvertAsRefTSliceU8Inst self inputs s
    let r ←
      vole.verify (direct.Lookup.Insts.Rotatable_vrfVoleRelation
        arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing) l proof.proof
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 := alloc.vec.Vec.deref proof.labels
      ok (core.result.Result.Ok s1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Slice keys.Label) (core.convert.FromSame error.Error) residual

end rotatable_vrf
