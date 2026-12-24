-- Written by lean/ties/translate.py from the crate rotatable-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.Rotatable.Types
import VrfRust.Rotatable.Ext
import VrfRust.Rotatable.Funs.AsconConstraints
import VrfRust.Rotatable.Funs.AsconMod
import VrfRust.Rotatable.Funs.Bits
import VrfRust.Rotatable.Funs.FieldGf320
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rotatable_vrf

variable [X : Ext]

/-- [rotatable_vrf::keys::key_witness_bits]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.key_witness_bits (size : ascon.KeySize) : Result Std.Usize := do
  let i ← ascon.constraints.lifted_key_bits size
  i + ascon.constraints.MIDPOINT_BITS

/-- [rotatable_vrf::keys::{impl core::clone::Clone for rotatable_vrf::keys::Label}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.Label.Insts.CoreCloneClone.clone
  (self : keys.Label) : Result keys.Label := do
  ok self

/-- Trait implementation: [rotatable_vrf::keys::{impl core::clone::Clone for rotatable_vrf::keys::Label}]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[reducible]
def _root_.rotatable_vrf.keys.Label.Insts.CoreCloneClone : core.clone.Clone keys.Label := {
  clone := keys.Label.Insts.CoreCloneClone.clone
}

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::Label}::BYTES]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.keys.Label.BYTES : Std.Usize := 40#usize

/-- [rotatable_vrf::keys::seed_point]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.seed_point (seed : Std.U128) : Result field.gf320.Gf320 := do
  let a ← hash.seed_point seed
  ok a

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::put_witness]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.put_witness
  (self : keys.SecretKey) (witness : Slice Std.U64) (start : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let witness1 ← ascon.constraints.Key.put_lifted self.key witness start
  let i ← ascon.constraints.lifted_key_bits self.public.size
  let midpoint ← start + i
  let input ← keys.seed_point self.public.seed
  ascon.constraints.Key.put_midpoint self.key witness1 midpoint input

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::public_key]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.public_key
  (self : keys.SecretKey) : Result keys.PublicKey := do
  ok self.public

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::key_size]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.key_size
  (self : keys.PublicKey) : Result ascon.KeySize := do
  ok self.size

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::check_opening]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.check_opening
  {R : Type} (voleringRingInst : vole.ring.Ring R) (self : keys.PublicKey)
  (witness : Slice R) (out : alloc.vec.Vec R) :
  Result (alloc.vec.Vec R)
  := do
  let len ← ascon.constraints.lifted_key_bits self.size
  let lifted ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      R) witness { «end» := len }
  let midpoint ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice R) witness
      { start := len }
  let out1 ← ascon.constraints.check_lifting voleringRingInst lifted out
  let input ← keys.seed_point self.seed
  ascon.constraints.check_call voleringRingInst self.size lifted input
    self.image midpoint out1

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::parity]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.parity (self : keys.PublicKey) : Result keys.Parity := do
  let i ← lift (self.seed &&& 1#u128)
  if i = 0#u128
  then ok keys.Parity.Even
  else ok keys.Parity.Odd

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::label_of_point]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.label_of_point
  (self : keys.SecretKey) (point : field.gf320.Gf320) : Result keys.Label := do
  let p ← keys.PublicKey.parity self.public
  let label ←
    match p with
    | keys.Parity.Even => ascon.Key.encrypt self.key point
    | keys.Parity.Odd => ascon.Key.decrypt self.key point
  let a ← field.gf320.Gf320.to_bytes label
  ok a

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::Affine}::apply]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.Affine.apply
  (self : keys.Affine) (x : field.gf320.Gf320) : Result field.gf320.Gf320 := do
  let g ← field.gf320.Gf320.mul self.factor x
  field.gf320.Gf320.add g self.offset

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::point]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.point
  (self : keys.PublicKey) (input : Slice Std.U8) :
  Result field.gf320.Gf320
  := do
  let a ← hash.input input
  keys.Affine.apply self.mask a

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::copied]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.copied (self : keys.PublicKey) : Result keys.PublicKey := do
  ok self

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::Label}::element]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.Label.element (self : keys.Label) : Result field.gf320.Gf320 := do
  field.gf320.Gf320.from_bytes self

/-- [rotatable_vrf::keys::SEED_BYTES]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.keys.SEED_BYTES : Std.Usize := 16#usize

/-- [rotatable_vrf::keys::{impl core::clone::Clone for rotatable_vrf::keys::Parity}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.Parity.Insts.CoreCloneClone.clone
  (self : keys.Parity) : Result keys.Parity := do
  ok self

/-- Trait implementation: [rotatable_vrf::keys::{impl core::clone::Clone for rotatable_vrf::keys::Parity}]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[reducible]
def _root_.rotatable_vrf.keys.Parity.Insts.CoreCloneClone : core.clone.Clone keys.Parity := {
  clone := keys.Parity.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rotatable_vrf::keys::{impl core::marker::Copy for rotatable_vrf::keys::Parity}]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[reducible]
def _root_.rotatable_vrf.keys.Parity.Insts.CoreMarkerCopy : core.marker.Copy keys.Parity := {
  cloneInst := keys.Parity.Insts.CoreCloneClone
}

/-- Trait implementation: [rotatable_vrf::keys::{impl core::marker::Copy for rotatable_vrf::keys::Label}]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[reducible]
def _root_.rotatable_vrf.keys.Label.Insts.CoreMarkerCopy : core.marker.Copy keys.Label := {
  cloneInst := keys.Label.Insts.CoreCloneClone
}

/-- [rotatable_vrf::keys::{impl core::clone::Clone for rotatable_vrf::keys::Affine}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.Affine.Insts.CoreCloneClone.clone
  (self : keys.Affine) : Result keys.Affine := do
  ok self

/-- [rotatable_vrf::keys::{impl core::clone::Clone for rotatable_vrf::keys::PublicKey}::clone]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.Insts.CoreCloneClone.clone
  (self : keys.PublicKey) : Result keys.PublicKey := do
  let ks ← ascon.KeySize.Insts.CoreCloneClone.clone self.size
  let i ← lift (core.clone.impls.CloneU128.clone self.seed)
  let g ← field.gf320.Gf320.Insts.CoreCloneClone.clone self.image
  let a ← keys.Affine.Insts.CoreCloneClone.clone self.mask
  ok { size := ks, seed := i, image := g, mask := a }

/-- Trait implementation: [rotatable_vrf::keys::{impl core::clone::Clone for rotatable_vrf::keys::PublicKey}]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[reducible]
def _root_.rotatable_vrf.keys.PublicKey.Insts.CoreCloneClone : core.clone.Clone keys.PublicKey := {
  clone := keys.PublicKey.Insts.CoreCloneClone.clone
}

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::BYTES]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[global_simps, irreducible] def _root_.rotatable_vrf.keys.PublicKey.BYTES : Std.Usize := 56#usize

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::new]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.new
  (size : ascon.KeySize) (seed : Std.U128) (image : field.gf320.Gf320) :
  Result keys.PublicKey
  := do
  let a ← hash.alpha seed image
  let b ← field.gf320.Gf320.is_zero a
  let a1 ←
    if b
    then
      ok (Array.make 5#usize [ 1#u64, 0#u64, 0#u64, 0#u64, 0#u64 ] : Array
        Std.U64 5#usize)
    else ok a
  let a2 ← hash.beta seed image
  ok { size, seed, image := image, mask := { factor := a1, offset := a2 } }

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::from_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.from_bytes
  (size : ascon.KeySize) (bytes : Slice Std.U8) :
  Result (core.result.Result keys.PublicKey error.Error)
  := do
  let i := Slice.len bytes
  if i != keys.PublicKey.BYTES
  then ok (core.result.Result.Err error.Error.BadLength)
  else
    let a ← bits.take 40#usize bytes keys.SEED_BYTES
    let image ← field.gf320.Gf320.from_bytes a
    let i1 ← bits.load_number bytes 0#usize
    let pk ← keys.PublicKey.new size i1 image
    ok (core.result.Result.Ok pk)

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::PublicKey}::to_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.PublicKey.to_bytes
  (self : keys.PublicKey) : Result (Array Std.U8 56#usize) := do
  let bytes := Array.repeat 56#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := keys.SEED_BYTES }
  let a ← lift (core.num.U128.to_le_bytes self.seed)
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let bytes1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) bytes1
      { start := keys.SEED_BYTES }
  let a1 ← field.gf320.Gf320.to_bytes self.image
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  ok (index_mut_back1 s5)

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::new]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.new
  (size : ascon.KeySize) (key : ascon.Key) (seed : Std.U128) :
  Result keys.SecretKey
  := do
  let g ← keys.seed_point seed
  let g1 ← ascon.Key.encrypt key g
  let «public» ← keys.PublicKey.new size seed g1
  ok { key, «public» }

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::generate]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.generate
  {G : Type} (rngCryptoRngInst : rng.CryptoRng G) (size : ascon.KeySize)
  (parity : keys.Parity) (rng1 : G) :
  Result ((core.result.Result keys.SecretKey error.Error) × G)
  := do
  let i ← ascon.KeySize.bits size
  let i1 ← i / 8#usize
  let key ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut key)
  let (r, rng2, s1) ← rngCryptoRngInst.fill rng1 s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let seed ← alloc.vec.from_elem core.clone.CloneU8 0#u8 keys.SEED_BYTES
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut seed)
    let (r1, rng3, s3) ← rngCryptoRngInst.fill rng2 s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let seed1 := deref_mut_back1 s3
      let s4 := alloc.vec.Vec.deref seed1
      let i2 ← bits.load_number s4 0#usize
      let i3 ← lift (~~~ 1#u128)
      let seed2 ← lift (i2 &&& i3)
      let (key1, seed3) ←
        match parity with
        | keys.Parity.Even => let key2 := deref_mut_back s1
                              ok (key2, seed2)
        | keys.Parity.Odd =>
          do
          let seed4 ← lift (seed2 ||| 1#u128)
          let key2 := deref_mut_back s1
          ok (key2, seed4)
      let s5 := alloc.vec.Vec.deref key1
      let r2 ← ascon.Key.from_bytes size s5
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let sk ← keys.SecretKey.new size val seed3
        ok (core.result.Result.Ok sk, rng3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keys.SecretKey (core.convert.FromSame error.Error) residual
        ok (r3, rng3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keys.SecretKey (core.convert.FromSame error.Error) residual
      ok (r2, rng3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keys.SecretKey (core.convert.FromSame error.Error) residual
    ok (r1, rng2)

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::generate_next]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.generate_next
  {G : Type} (rngCryptoRngInst : rng.CryptoRng G) (self : keys.SecretKey)
  (rng1 : G) :
  Result ((core.result.Result keys.SecretKey error.Error) × G)
  := do
  let p ← keys.PublicKey.parity self.public
  let parity ←
    match p with
    | keys.Parity.Even => ok keys.Parity.Odd
    | keys.Parity.Odd => ok keys.Parity.Even
  keys.SecretKey.generate rngCryptoRngInst self.public.size parity rng1

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::from_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.from_bytes
  (size : ascon.KeySize) (bytes : Slice Std.U8) :
  Result (core.result.Result keys.SecretKey error.Error)
  := do
  let i ← ascon.KeySize.bits size
  let len ← i / 8#usize
  let i1 := Slice.len bytes
  let i2 ← len + keys.SEED_BYTES
  if i1 != i2
  then ok (core.result.Result.Err error.Error.BadLength)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := len }
    let r ← ascon.Key.from_bytes size s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 ← bits.load_number bytes len
      let sk ← keys.SecretKey.new size val i3
      ok (core.result.Result.Ok sk)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keys.SecretKey (core.convert.FromSame error.Error) residual

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::to_bytes]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.to_bytes
  (self : keys.SecretKey) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.key.words)
  let i ← ascon.KeySize.bits self.public.size
  let i1 ← i / 8#usize
  let bytes ← bits.write (alloc.vec.Vec.new Std.U8) s i1
  let a ← lift (core.num.U128.to_le_bytes self.public.seed)
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::label]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.label
  {T : Type} (coreconvertAsRefTSliceU8Inst : core.convert.AsRef T (Slice
  Std.U8)) (self : keys.SecretKey) (input : T) :
  Result keys.Label
  := do
  let s ← coreconvertAsRefTSliceU8Inst.as_ref input
  let g ← keys.PublicKey.point self.public s
  keys.SecretKey.label_of_point self g

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::SecretKey}::point_of_label]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.SecretKey.point_of_label
  (self : keys.SecretKey) (label : keys.Label) : Result field.gf320.Gf320 := do
  let p ← keys.PublicKey.parity self.public
  match p with
  | keys.Parity.Even =>
    let g ← keys.Label.element label
    ascon.Key.decrypt self.key g
  | keys.Parity.Odd =>
    let g ← keys.Label.element label
    ascon.Key.encrypt self.key g

/-- Trait implementation: [rotatable_vrf::keys::{impl core::clone::Clone for rotatable_vrf::keys::Affine}]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[reducible]
def _root_.rotatable_vrf.keys.Affine.Insts.CoreCloneClone : core.clone.Clone keys.Affine := {
  clone := keys.Affine.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rotatable_vrf::keys::{impl core::marker::Copy for rotatable_vrf::keys::Affine}]
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
@[reducible]
def _root_.rotatable_vrf.keys.Affine.Insts.CoreMarkerCopy : core.marker.Copy keys.Affine := {
  cloneInst := keys.Affine.Insts.CoreCloneClone
}

/-- [rotatable_vrf::keys::{rotatable_vrf::keys::Affine}::between]:
    Source: 'designs/d-sys-transparency/rust/src/keys.rs' -/
def _root_.rotatable_vrf.keys.Affine.between
  («from» : keys.Affine) («to» : keys.Affine) : Result keys.Affine := do
  let g ← field.gf320.Gf320.invert «from».factor
  let factor ← field.gf320.Gf320.mul «to».factor g
  let g1 ← field.gf320.Gf320.mul factor «from».offset
  let g2 ← field.gf320.Gf320.add g1 «to».offset
  ok { factor, offset := g2 }

end rotatable_vrf
