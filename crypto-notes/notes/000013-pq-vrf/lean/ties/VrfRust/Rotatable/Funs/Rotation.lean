-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.AsconCircuit
import VrfRust.Rotatable.Funs.AsconConstraints
import VrfRust.Rotatable.Funs.AsconMod
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.FieldGf320
import VrfRust.Rotatable.Funs.Keys
import VrfRust.Rotatable.Funs.ListCircuit
import VrfRust.Rotatable.Funs.ListMod
import VrfRust.Rotatable.Funs.ListProver
import VrfRust.Rotatable.Funs.ListRows
import VrfRust.Rotatable.Funs.ListTrace
import VrfRust.Rotatable.Funs.ListVerifier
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

/-- [rotatable_vrf::rotation::MAX_LOG_ROWS]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.rotation.MAX_LOG_ROWS : Std.Usize := 20#usize

/-- [rotatable_vrf::rotation::{impl core::clone::Clone for rotatable_vrf::rotation::RotationProof}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.RotationProof.Insts.CoreCloneClone.clone
  (self : rotation.RotationProof) : Result rotation.RotationProof := do
  let p ← vole.proof.Proof.Insts.CoreCloneClone.clone self
  ok p

/-- Trait implementation: [rotatable_vrf::rotation::{impl core::clone::Clone for rotatable_vrf::rotation::RotationProof}]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[reducible]
def _root_.rotatable_vrf.rotation.RotationProof.Insts.CoreCloneClone : core.clone.Clone
  rotation.RotationProof := {
  clone := rotation.RotationProof.Insts.CoreCloneClone.clone
}

/-- [rotatable_vrf::rotation::shape]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.shape
  (size : ascon.KeySize) (log_rows : Std.Usize) : Result vole.proof.Shape := do
  let i ← keys.key_witness_bits size
  let i1 ← 2#usize * i
  let i2 ← 2#usize * vrf_primitives.ascon.ROUNDS
  let i3 ← list.messages_per_layer log_rows field.gf320.Gf320.BITS
  let i4 ← i2 * i3
  ok { witness_bits := i1, pads := i4 }

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::RotationProof}::from_bytes]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.rotation.RotationProof.from_bytes_loop.body
  (size : ascon.KeySize) (bytes : Slice Std.U8) (log_rows : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if log_rows < rotation.MAX_LOG_ROWS
  then
    let s ← rotation.shape size log_rows
    let i ← vole.proof.Shape.proof_bytes s
    let i1 := Slice.len bytes
    if i != i1
    then let log_rows1 ← log_rows + 1#usize
         ok (cont log_rows1)
    else ok (done log_rows)
  else ok (done log_rows)

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::RotationProof}::from_bytes]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.rotation.RotationProof.from_bytes_loop
  (size : ascon.KeySize) (bytes : Slice Std.U8) (log_rows : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun log_rows1 => rotation.RotationProof.from_bytes_loop.body size bytes
      log_rows1)
    log_rows

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::RotationProof}::from_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.RotationProof.from_bytes
  (size : ascon.KeySize) (bytes : Slice Std.U8) :
  Result (core.result.Result rotation.RotationProof error.Error)
  := do
  let log_rows ←
    rotation.RotationProof.from_bytes_loop size bytes list.rows.MIN_LOG_ROWS
  let s ← rotation.shape size log_rows
  let r ← vole.proof.Proof.from_bytes s bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rotation.RotationProof (core.convert.FromSame error.Error) residual

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::RotationProof}::to_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.RotationProof.to_bytes
  (self : rotation.RotationProof) : Result (alloc.vec.Vec Std.U8) := do
  vole.proof.Proof.to_bytes self

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Rotation}::MIN_SHARD]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.rotation.Rotation.MIN_SHARD : Result Std.Usize :=
  1#usize <<< list.rows.MIN_LOG_ROWS

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Rotation}::MAX_SHARD]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[global_simps, irreducible]
def _root_.rotatable_vrf.rotation.Rotation.MAX_SHARD : Result Std.Usize :=
  1#usize <<< rotation.MAX_LOG_ROWS

/-- [rotatable_vrf::rotation::circuit]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.circuit
  (size : ascon.KeySize) (remask : keys.Affine) :
  Result list.circuit.Circuit
  := do
  let bits1 ← ascon.KeySize.bits size
  let i ← 2#usize * field.gf320.Gf320.BITS
  let i1 ← 2#usize * bits1
  let builder ← list.circuit.Builder.new i i1
  let state ← list.circuit.wires 0#usize field.gf320.Gf320.BITS
  let i2 ← 2#usize * field.gf320.Gf320.BITS
  let v ← list.circuit.wires i2 bits1
  let s := alloc.vec.Vec.deref v
  let (builder1, state1) ← ascon.circuit.encrypt builder state size s
  let s1 := alloc.vec.Vec.deref state1
  let (state2, builder2) ← ascon.circuit.scale builder1 s1 remask.factor
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut state2)
  let (builder3, s3) ← ascon.circuit.add_constant builder2 s2 remask.offset
  let state3 := deref_mut_back s3
  let i3 ← 2#usize * field.gf320.Gf320.BITS
  let i4 ← i3 + bits1
  let v1 ← list.circuit.wires i4 bits1
  let s4 := alloc.vec.Vec.deref v1
  let (builder4, state4) ← ascon.circuit.encrypt builder3 state3 size s4
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut state4)
  let v2 ← list.circuit.wires field.gf320.Gf320.BITS field.gf320.Gf320.BITS
  let s6 := alloc.vec.Vec.deref v2
  let (builder5, s7) ← ascon.circuit.add builder4 s5 0#usize s6
  let state5 := deref_mut_back1 s7
  list.circuit.Builder.finish builder5 state5

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Rotation}::new]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Rotation.new
  (old : keys.PublicKey) (new : keys.PublicKey) :
  Result (core.result.Result rotation.Rotation error.Error)
  := do
  let ks ← keys.PublicKey.key_size old
  let i ← ascon.KeySize.bits ks
  let ks1 ← keys.PublicKey.key_size new
  let i1 ← ascon.KeySize.bits ks1
  if i != i1
  then ok (core.result.Result.Err error.Error.MixedKeySizes)
  else
    let p ← keys.PublicKey.parity old
    let p1 ← keys.PublicKey.parity new
    match p with
    | keys.Parity.Even =>
      match p1 with
      | keys.Parity.Even => ok (core.result.Result.Err error.Error.SameParity)
      | keys.Parity.Odd =>
        let ks2 ← keys.PublicKey.key_size old
        let a ← keys.Affine.between new.mask old.mask
        let circuit ← rotation.circuit ks2 a
        let pk ← keys.PublicKey.copied new
        let pk1 ← keys.PublicKey.copied old
        let p2 ← keys.PublicKey.parity old
        let a1 ← list.circuit.Circuit.digest circuit
        ok (core.result.Result.Ok
          {
            odd := pk,
            even := pk1,
            old_parity := p2,
            circuit,
            circuit_digest := a1
          })
    | keys.Parity.Odd =>
      match p1 with
      | keys.Parity.Even =>
        let ks2 ← keys.PublicKey.key_size old
        let a ← keys.Affine.between old.mask new.mask
        let circuit ← rotation.circuit ks2 a
        let pk ← keys.PublicKey.copied old
        let pk1 ← keys.PublicKey.copied new
        let p2 ← keys.PublicKey.parity old
        let a1 ← list.circuit.Circuit.digest circuit
        ok (core.result.Result.Ok
          {
            odd := pk,
            even := pk1,
            old_parity := p2,
            circuit,
            circuit_digest := a1
          })
      | keys.Parity.Odd => ok (core.result.Result.Err error.Error.SameParity)

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Rotation}::key_size]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Rotation.key_size
  (self : rotation.Rotation) : Result ascon.KeySize := do
  keys.PublicKey.key_size self.odd

/-- [rotatable_vrf::rotation::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::rotation::Shard<'_0>}::constraints]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Shard.Insts.Rotatable_vrfVoleRelation.constraints
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : rotation.Shard)
  (witness : Slice R) (messages : vole.channel.Receiver R) :
  Result ((alloc.vec.Vec R) × (vole.channel.Receiver R))
  := do
  let size ← rotation.Rotation.key_size self.rotation
  let len ← keys.key_witness_bits size
  let odd ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) witness { «end» := len }
  let even ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice R) witness
      { start := len }
  let constraints ←
    keys.PublicKey.check_opening voleringRingInst self.rotation.odd odd
      (alloc.vec.Vec.new R)
  let constraints1 ←
    keys.PublicKey.check_opening voleringRingInst self.rotation.even even
      constraints
  let i ← ascon.constraints.lifted_key_bits size
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) odd { «end» := i }
  let key ←
    ascon.constraints.push_key_bits voleringRingInst s (alloc.vec.Vec.new R)
  let i1 ← ascon.constraints.lifted_key_bits size
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) even { «end» := i1 }
  let key1 ← ascon.constraints.push_key_bits voleringRingInst s1 key
  let s2 := alloc.vec.Vec.deref key1
  let (messages1, constraints2) ←
    list.verifier.constraints voleringRingInst self.rotation.circuit 
      self.rows s2 messages constraints1
  ok (constraints2, messages1)

/-- [rotatable_vrf::rotation::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::rotation::Shard<'_0>}::first_hash]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Shard.Insts.Rotatable_vrfVoleRelation.first_hash
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : rotation.Shard)
  (first : vole.proof.First) :
  Result (Array Std.U8 32#usize)
  := do
  let a := self.rotation.odd.image
  let a1 := self.rotation.even.image
  hash.first_of_shard
    (Array.make 2#usize [ self.rotation.odd.seed, self.rotation.even.seed ])
    (Array.make 2#usize [ a, a1 ]) self.rotation.circuit_digest
    self.rows_digest first

/-- [rotatable_vrf::rotation::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::rotation::Shard<'_0>}::shape]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Shard.Insts.Rotatable_vrfVoleRelation.shape
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : rotation.Shard) :
  Result vole.proof.Shape
  := do
  let ks ← rotation.Rotation.key_size self.rotation
  let i ← list.rows.Rows.impl.log_len self.rows
  rotation.shape ks i

/-- Trait implementation: [rotatable_vrf::rotation::{impl rotatable_vrf::vole::Relation<R> for rotatable_vrf::rotation::Shard<'_0>}]
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[reducible]
def _root_.rotatable_vrf.rotation.Shard.Insts.Rotatable_vrfVoleRelation {R : Type} (voleringRingInst
  : vole.ring.Ring R) : vole.Relation rotation.Shard R := {
  shape := rotation.Shard.Insts.Rotatable_vrfVoleRelation.shape
    voleringRingInst
  first_hash := rotation.Shard.Insts.Rotatable_vrfVoleRelation.first_hash
    voleringRingInst
  constraints := rotation.Shard.Insts.Rotatable_vrfVoleRelation.constraints
    voleringRingInst
}

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Shard<'a>}::new]: loop body 0:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.rotation.Shard.new_loop0.body
  (old : Slice keys.Label) (log_rows : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if log_rows < rotation.MAX_LOG_ROWS
  then
    let i ← 1#usize <<< log_rows
    let i1 := Slice.len old
    if i != i1
    then let log_rows1 ← log_rows + 1#usize
         ok (cont log_rows1)
    else ok (done log_rows)
  else ok (done log_rows)

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Shard<'a>}::new]: loop 0:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.rotation.Shard.new_loop0
  (old : Slice keys.Label) (log_rows : Std.Usize) : Result Std.Usize := do
  loop
    (fun log_rows1 => rotation.Shard.new_loop0.body old log_rows1)
    log_rows

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Shard<'a>}::new]: loop body 1:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[rust_loop_body]
def _root_.rotatable_vrf.rotation.Shard.new_loop1.body
  (odd : Slice keys.Label) (even : Slice keys.Label)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 10#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 10#usize))) (alloc.vec.Vec (Array Std.U64 10#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let l ← Slice.index_usize odd i
    let g ← keys.Label.element l
    let l1 ← Slice.index_usize even i
    let g1 ← keys.Label.element l1
    let i1 ← Array.index_usize g 0#usize
    let i2 ← Array.index_usize g 1#usize
    let i3 ← Array.index_usize g 2#usize
    let i4 ← Array.index_usize g 3#usize
    let i5 ← Array.index_usize g 4#usize
    let i6 ← Array.index_usize g1 0#usize
    let i7 ← Array.index_usize g1 1#usize
    let i8 ← Array.index_usize g1 2#usize
    let i9 ← Array.index_usize g1 3#usize
    let i10 ← Array.index_usize g1 4#usize
    let rows1 ←
      alloc.vec.Vec.push rows
        (Array.make 10#usize [ i1, i2, i3, i4, i5, i6, i7, i8, i9, i10 ] :
        Array Std.U64 10#usize)
    ok (cont (iter1, rows1))

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Shard<'a>}::new]: loop 1:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
@[rust_loop]
def _root_.rotatable_vrf.rotation.Shard.new_loop1
  (iter : core.ops.range.Range Std.Usize) (odd : Slice keys.Label)
  (even : Slice keys.Label) (rows : alloc.vec.Vec (Array Std.U64 10#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 10#usize))
  := do
  loop
    (fun (iter1, rows1) => rotation.Shard.new_loop1.body odd even iter1 rows1)
    (iter, rows)

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Shard<'a>}::new]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Shard.new
  (rotation1 : rotation.Rotation) (old : Slice keys.Label)
  (new : Slice keys.Label) :
  Result (core.result.Result rotation.Shard error.Error)
  := do
  let log_rows ← rotation.Shard.new_loop0 old list.rows.MIN_LOG_ROWS
  let i ← 1#usize <<< log_rows
  let i1 := Slice.len old
  if i != i1
  then ok (core.result.Result.Err error.Error.BadShard)
  else
    let i2 := Slice.len old
    let i3 := Slice.len new
    if i2 != i3
    then ok (core.result.Result.Err error.Error.BadShard)
    else
      let (p, odd, even) ←
        match rotation1.old_parity with
        | keys.Parity.Even => ok (keys.Parity.Even, new, old)
        | keys.Parity.Odd => ok (keys.Parity.Odd, old, new)
      let i4 := Slice.len odd
      let rows := alloc.vec.Vec.with_capacity (Array Std.U64 10#usize) i4
      let i5 := Slice.len odd
      let rows1 ←
        rotation.Shard.new_loop1 { start := 0#usize, «end» := i5 } odd even
          rows
      let s := alloc.vec.Vec.deref rows1
      let r ← list.rows.Rows.new log_rows s
      let s1 := alloc.vec.Vec.deref rows1
      let a ← hash.rows s1
      ok (core.result.Result.Ok
        {
          rotation := { rotation1 with old_parity := p },
          rows := r,
          rows_digest := a
        })

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Rotation}::verify]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Rotation.verify
  (self : rotation.Rotation) (old : Slice keys.Label) (new : Slice keys.Label)
  (proof : rotation.RotationProof) :
  Result (core.result.Result Unit error.Error)
  := do
  let r ← rotation.Shard.new self old new
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue s =>
    vole.verify (rotation.Shard.Insts.Rotatable_vrfVoleRelation
      arch.poly.Gf128.Insts.Rotatable_vrfVoleRingRing) s proof
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame error.Error) residual

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Rotator<'a>}::new]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Rotator.impl.new
  (old : keys.SecretKey) (new : keys.SecretKey) :
  Result (core.result.Result rotation.Rotator error.Error)
  := do
  let pk ← keys.SecretKey.public_key old
  let pk1 ← keys.SecretKey.public_key new
  let r ← rotation.Rotation.new pk pk1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let pk2 ← keys.SecretKey.public_key old
    let pk3 ← keys.SecretKey.public_key new
    let remask ← keys.Affine.between pk2.mask pk3.mask
    let trace ← list.trace.Trace.new val.circuit
    ok (core.result.Result.Ok { old, new, remask, rotation := val, trace })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      rotation.Rotator (core.convert.FromSame error.Error) residual

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Rotator<'a>}::relabel]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Rotator.relabel
  (self : rotation.Rotator) (old : keys.Label) : Result keys.Label := do
  let point ← keys.SecretKey.point_of_label self.old old
  let g ← keys.Affine.apply self.remask point
  keys.SecretKey.label_of_point self.new g

/-- [rotatable_vrf::rotation::{rotatable_vrf::rotation::Rotator<'a>}::prove]:
    Source: 'designs/d-sys-transparency/rust/src/rotation.rs' -/
def _root_.rotatable_vrf.rotation.Rotator.prove
  {G : Type} (rngCryptoRngInst : rng.CryptoRng G) (self : rotation.Rotator)
  (old : Slice keys.Label) (new : Slice keys.Label) (rng1 : G) :
  Result ((core.result.Result rotation.RotationProof error.Error) ×
    rotation.Rotator × G)
  := do
  let r ← rotation.Shard.new self.rotation old new
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue s =>
    let size ← rotation.Rotation.key_size self.rotation
    let i ← list.rows.Rows.impl.log_len s.rows
    let shape ← rotation.shape size i
    let i1 ← vole.coin_count shape
    let (r1, rng2) ← rng.numbers rngCryptoRngInst rng1 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (p, odd, even) ←
        match self.rotation.old_parity with
        | keys.Parity.Even => ok (keys.Parity.Even, self.new, self.old)
        | keys.Parity.Odd => ok (keys.Parity.Odd, self.old, self.new)
      let witness ← bits.zeros shape.witness_bits
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut witness)
      let s2 ← keys.SecretKey.put_witness odd s1 0#usize
      let witness1 := deref_mut_back s2
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut witness1)
      let i2 ← keys.key_witness_bits size
      let s4 ← keys.SecretKey.put_witness even s3 i2
      let i3 ← ascon.KeySize.bits size
      let i4 ← 2#usize * i3
      let key ← bits.zeros i4
      let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut key)
      let s6 ← lift (Array.to_slice odd.key.words)
      let i5 ← ascon.KeySize.bits size
      let s7 ← bits.put_all s5 0#usize s6 i5
      let key1 := deref_mut_back2 s7
      let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut key1)
      let i6 ← ascon.KeySize.bits size
      let s9 ← lift (Array.to_slice even.key.words)
      let i7 ← ascon.KeySize.bits size
      let s10 ← bits.put_all s8 i6 s9 i7
      let witness2 := deref_mut_back1 s4
      let s11 := alloc.vec.Vec.deref witness2
      let s12 := alloc.vec.Vec.deref val
      let prover ←
        vole.Prover.new (rotation.Shard.Insts.Rotatable_vrfVoleRelation
          vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing) s s11 s12
      let sender ← vole.Prover.sender prover shape
      let key2 := deref_mut_back3 s10
      let s13 := alloc.vec.Vec.deref key2
      let (t, sender1) ←
        list.prover.prove self.rotation.circuit self.trace s.rows s13 sender
      let r2 ←
        vole.Prover.finish (rotation.Shard.Insts.Rotatable_vrfVoleRelation
          vole.ring.Polynomial.Insts.Rotatable_vrfVoleRingRing) prover s
          sender1.sent
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok val1,
          {
            self
              with
              rotation := { self.rotation with old_parity := p }, trace := t
          }, rng2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            rotation.RotationProof (core.convert.FromSame error.Error) residual
        ok (r3,
          {
            self
              with
              rotation := { self.rotation with old_parity := p }, trace := t
          }, rng2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          rotation.RotationProof (core.convert.FromSame error.Error) residual
      ok (r2, self, rng2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        rotation.RotationProof (core.convert.FromSame error.Error) residual
    ok (r1, self, rng1)

end rotatable_vrf
