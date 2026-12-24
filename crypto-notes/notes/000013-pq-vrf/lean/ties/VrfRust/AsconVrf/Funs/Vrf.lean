-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.AsconCommitment
import VrfRust.AsconVrf.Funs.AsconFunction
import VrfRust.AsconVrf.Funs.AsconStatement
import VrfRust.AsconVrf.Funs.LeanProof
import VrfRust.AsconVrf.Funs.LeanProver
import VrfRust.AsconVrf.Funs.LeanVerifier
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::vrf::{impl core::clone::Clone for ascon_vrf::vrf::PublicKey}::clone]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreCloneClone.clone
  (self : vrf.PublicKey) : Result vrf.PublicKey := do
  ok self

/-- [ascon_vrf::vrf::{impl core::clone::Clone for ascon_vrf::vrf::SecretKey}::clone]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.SecretKey.Insts.CoreCloneClone.clone
  (self : vrf.SecretKey) : Result vrf.SecretKey := do
  let k ← ascon.function.Key.Insts.CoreCloneClone.clone self.key
  let pk ← vrf.PublicKey.Insts.CoreCloneClone.clone self.public_key
  ok { key := k, public_key := pk }

/-- Trait implementation: [ascon_vrf::vrf::{impl core::clone::Clone for ascon_vrf::vrf::SecretKey}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.SecretKey.Insts.CoreCloneClone : core.clone.Clone vrf.SecretKey := {
  clone := vrf.SecretKey.Insts.CoreCloneClone.clone
}

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::SecretKey}::BYTES]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.vrf.SecretKey.BYTES : Result Std.Usize :=
  ascon.commitment.KeyCommitment.SEED_BYTES + ascon.function.Key.BYTES

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::SecretKey}::from_bytes]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.SecretKey.from_bytes
  (bytes : Array Std.U8 33#usize) : Result vrf.SecretKey := do
  let seed := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := ascon.commitment.KeyCommitment.SEED_BYTES }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let key := Array.repeat 17#usize 0#u8
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut key)
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) bytes
      { start := ascon.commitment.KeyCommitment.SEED_BYTES }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let key1 := to_slice_mut_back1 s5
  let key2 ← ascon.function.Key.from_bytes key1
  let seed1 := to_slice_mut_back s2
  let kc ← ascon.commitment.KeyCommitment.new seed1 key2
  ok { key := key2, public_key := kc }

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::SecretKey}::to_bytes]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.SecretKey.to_bytes
  (self : vrf.SecretKey) : Result (Array Std.U8 33#usize) := do
  let bytes := Array.repeat 33#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := ascon.commitment.KeyCommitment.SEED_BYTES }
  let kc := self.public_key
  let s1 ← ascon.commitment.KeyCommitment.seed kc
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let bytes1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) bytes1
      { start := ascon.commitment.KeyCommitment.SEED_BYTES }
  let a ← ascon.function.Key.to_bytes self.key
  let s4 ← lift (Array.to_slice a)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  ok (index_mut_back1 s5)

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::SecretKey}::public_key]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.SecretKey.impl.public_key
  (self : vrf.SecretKey) : Result vrf.PublicKey := do
  ok self.public_key

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::Output}::of]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.Output.of
  (statement : ascon.statement.Statement) : Result vrf.Output := do
  let key := statement.commitment
  let a ← oracle.output key statement.input statement.value
  ok a

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::SecretKey}::evaluate]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.SecretKey.evaluate
  (self : vrf.SecretKey) (input : Slice Std.U8) : Result vrf.Output := do
  let kc := self.public_key
  let s ← ascon.statement.Statement.evaluate kc input self.key
  vrf.Output.of s

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::SecretKey}::prove]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.SecretKey.prove
  (self : vrf.SecretKey) (params : lean.params.Params) (input : Slice Std.U8) :
  Result (vrf.Output × lean.proof.Proof)
  := do
  let kc := self.public_key
  let statement ← ascon.statement.Statement.evaluate kc input self.key
  let wb ← ascon.statement.Statement.witness statement self.key
  let proof ← lean.prover.prove params statement wb
  let o ← vrf.Output.of statement
  ok (o, proof)

/-- [ascon_vrf::vrf::exact_length]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.exact_length
  (N : Std.Usize) (bytes : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 N) error.Error)
  := do
  let i := Slice.len bytes
  if i != N
  then
    let i1 := Slice.len bytes
    ok (core.result.Result.Err (error.Error.Length N i1))
  else
    let array := Array.repeat N 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut array)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes
    let array1 := to_slice_mut_back s1
    ok (core.result.Result.Ok array1)

/-- [ascon_vrf::vrf::{impl core::convert::TryFrom<&'_0 [u8], ascon_vrf::error::Error> for ascon_vrf::vrf::SecretKey}::try_from]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.SecretKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
  (bytes : Slice Std.U8) :
  Result (core.result.Result vrf.SecretKey error.Error)
  := do
  let r ← vrf.exact_length 33#usize bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let sk ← vrf.SecretKey.from_bytes val
    ok (core.result.Result.Ok sk)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      vrf.SecretKey (core.convert.FromSame error.Error) residual

/-- Trait implementation: [ascon_vrf::vrf::{impl core::convert::TryFrom<&'_0 [u8], ascon_vrf::error::Error> for ascon_vrf::vrf::SecretKey}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.SecretKey.Insts.CoreConvertTryFromShared0SliceU8Error :
  core.convert.TryFrom vrf.SecretKey (Slice Std.U8) error.Error := {
  try_from :=
    vrf.SecretKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
}

/-- Trait implementation: [ascon_vrf::vrf::{impl core::clone::Clone for ascon_vrf::vrf::PublicKey}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreCloneClone : core.clone.Clone vrf.PublicKey := {
  clone := vrf.PublicKey.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::vrf::{impl core::marker::Copy for ascon_vrf::vrf::PublicKey}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreMarkerCopy : core.marker.Copy vrf.PublicKey := {
  cloneInst := vrf.PublicKey.Insts.CoreCloneClone
}

/-- Trait implementation: [ascon_vrf::vrf::{impl core::marker::StructuralPartialEq for ascon_vrf::vrf::PublicKey}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq vrf.PublicKey := {
}

/-- [ascon_vrf::vrf::{impl core::cmp::PartialEq<ascon_vrf::vrf::PublicKey> for ascon_vrf::vrf::PublicKey}::eq]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  (self : vrf.PublicKey) (other : vrf.PublicKey) : Result Bool := do
  ascon.commitment.KeyCommitment.Insts.CoreCmpPartialEqKeyCommitment.eq self
    other

/-- Trait implementation: [ascon_vrf::vrf::{impl core::cmp::PartialEq<ascon_vrf::vrf::PublicKey> for ascon_vrf::vrf::PublicKey}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreCmpPartialEqPublicKey : core.cmp.PartialEq
  vrf.PublicKey vrf.PublicKey := {
  eq := vrf.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
}

/-- [ascon_vrf::vrf::{impl core::cmp::Eq for ascon_vrf::vrf::PublicKey}::assert_fields_are_eq]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreCmpEq.assert_fields_are_eq
  (self : vrf.PublicKey) : Result Unit := do
  ok ()

/-- Trait implementation: [ascon_vrf::vrf::{impl core::cmp::Eq for ascon_vrf::vrf::PublicKey}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreCmpEq : core.cmp.Eq vrf.PublicKey := {
  partialEqInst := vrf.PublicKey.Insts.CoreCmpPartialEqPublicKey
  assert_fields_are_eq := vrf.PublicKey.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::PublicKey}::BYTES]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.vrf.PublicKey.BYTES : Result Std.Usize :=
  ascon.commitment.KeyCommitment.BYTES

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::PublicKey}::from_bytes]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.PublicKey.from_bytes
  (bytes : Array Std.U8 56#usize) : Result vrf.PublicKey := do
  ok bytes

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::PublicKey}::to_bytes]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.PublicKey.to_bytes
  (self : vrf.PublicKey) : Result (Array Std.U8 56#usize) := do
  ok self

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::PublicKey}::verify]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.PublicKey.verify
  (self : vrf.PublicKey) (input : Slice Std.U8) (proof : lean.proof.Proof) :
  Result (core.result.Result vrf.Output error.Error)
  := do
  let a ← lean.proof.Proof.value proof
  let r ← lean.verifier.verify { commitment := self, input, value := a } proof
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← vrf.Output.of { commitment := self, input, value := a }
    ok (core.result.Result.Ok o)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      vrf.Output (core.convert.FromSame error.Error) residual

/-- [ascon_vrf::vrf::{impl core::convert::TryFrom<&'_0 [u8], ascon_vrf::error::Error> for ascon_vrf::vrf::PublicKey}::try_from]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
  (bytes : Slice Std.U8) :
  Result (core.result.Result vrf.PublicKey error.Error)
  := do
  let r ← vrf.exact_length 56#usize bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let pk ← vrf.PublicKey.from_bytes val
    ok (core.result.Result.Ok pk)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      vrf.PublicKey (core.convert.FromSame error.Error) residual

/-- Trait implementation: [ascon_vrf::vrf::{impl core::convert::TryFrom<&'_0 [u8], ascon_vrf::error::Error> for ascon_vrf::vrf::PublicKey}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.PublicKey.Insts.CoreConvertTryFromShared0SliceU8Error :
  core.convert.TryFrom vrf.PublicKey (Slice Std.U8) error.Error := {
  try_from :=
    vrf.PublicKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
}

/-- [ascon_vrf::vrf::{impl core::clone::Clone for ascon_vrf::vrf::Output}::clone]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.Output.Insts.CoreCloneClone.clone
  (self : vrf.Output) : Result vrf.Output := do
  ok self

/-- Trait implementation: [ascon_vrf::vrf::{impl core::clone::Clone for ascon_vrf::vrf::Output}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.Output.Insts.CoreCloneClone : core.clone.Clone vrf.Output := {
  clone := vrf.Output.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ascon_vrf::vrf::{impl core::marker::Copy for ascon_vrf::vrf::Output}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.Output.Insts.CoreMarkerCopy : core.marker.Copy vrf.Output := {
  cloneInst := vrf.Output.Insts.CoreCloneClone
}

/-- Trait implementation: [ascon_vrf::vrf::{impl core::marker::StructuralPartialEq for ascon_vrf::vrf::Output}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.Output.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq vrf.Output := {
}

/-- [ascon_vrf::vrf::{impl core::cmp::PartialEq<ascon_vrf::vrf::Output> for ascon_vrf::vrf::Output}::eq]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.Output.Insts.CoreCmpPartialEqOutput.eq
  (self : vrf.Output) (other : vrf.Output) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self other

/-- Trait implementation: [ascon_vrf::vrf::{impl core::cmp::PartialEq<ascon_vrf::vrf::Output> for ascon_vrf::vrf::Output}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.Output.Insts.CoreCmpPartialEqOutput : core.cmp.PartialEq vrf.Output
  vrf.Output := {
  eq := vrf.Output.Insts.CoreCmpPartialEqOutput.eq
}

/-- [ascon_vrf::vrf::{impl core::cmp::Eq for ascon_vrf::vrf::Output}::assert_fields_are_eq]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.Output.Insts.CoreCmpEq.assert_fields_are_eq
  (self : vrf.Output) : Result Unit := do
  ok ()

/-- Trait implementation: [ascon_vrf::vrf::{impl core::cmp::Eq for ascon_vrf::vrf::Output}]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.Output.Insts.CoreCmpEq : core.cmp.Eq vrf.Output := {
  partialEqInst := vrf.Output.Insts.CoreCmpPartialEqOutput
  assert_fields_are_eq := vrf.Output.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ascon_vrf::vrf::{ascon_vrf::vrf::Output}::to_bytes]:
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
def _root_.ascon_vrf.vrf.Output.to_bytes
  (self : vrf.Output) : Result (Array Std.U8 32#usize) := do
  ok self

end ascon_vrf
