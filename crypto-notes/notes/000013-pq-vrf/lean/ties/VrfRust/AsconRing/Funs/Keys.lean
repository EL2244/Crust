-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconRing.Types
import VrfRust.AsconRing.Ext
import VrfRust.AsconRing.Funs.Circuit
import VrfRust.AsconRing.Funs.Function
import VrfRust.AsconRing.Funs.PrimitivesBits
import VrfRust.AsconRing.Funs.Ring
import VrfRust.AsconRing.Funs.VoleithMod
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

variable [X : Ext]

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::SecretKey}::BYTES]
    Source: 'designs/d-ring/rust/src/keys.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.keys.SecretKey.BYTES : Std.Usize := 20#usize

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::SecretKey}::from_bytes]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.SecretKey.from_bytes
  (bytes : Array Std.U8 20#usize) : Result keys.SecretKey := do
  let s ← lift (Array.to_slice bytes)
  let i ← primitives.bits.read s 0#usize 64#usize
  let s1 ← lift (Array.to_slice bytes)
  let i1 ← primitives.bits.read s1 64#usize 64#usize
  let s2 ← lift (Array.to_slice bytes)
  let i2 ← primitives.bits.read s2 128#usize 32#usize
  ok { k1 := i, k2 := i1, k3 := i2 }

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::SecretKey}::to_bytes]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.SecretKey.to_bytes
  (self : keys.SecretKey) : Result (Array Std.U8 20#usize) := do
  let bytes := Array.repeat 20#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← primitives.bits.write s 0#usize 64#usize self.k1
  let bytes1 := to_slice_mut_back s1
  let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut bytes1)
  let s3 ← primitives.bits.write s2 64#usize 64#usize self.k2
  let bytes2 := to_slice_mut_back1 s3
  let (s4, to_slice_mut_back2) ← lift (Array.to_slice_mut bytes2)
  let s5 ← primitives.bits.write s4 128#usize 32#usize self.k3
  ok (to_slice_mut_back2 s5)

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::SecretKey}::public_key]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.SecretKey.public_key
  (self : keys.SecretKey) : Result keys.PublicKey := do
  let a ← oracle.key_point
  let s ← function.Key.apply vrf_primitives.U64.Insts.Vrf_primitivesAsconLane self a
  ok s

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::SecretKey}::value]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.SecretKey.value
  (self : keys.SecretKey) (input : Slice Std.U8) :
  Result (Array Std.U64 5#usize)
  := do
  let a ← oracle.input_point input
  function.Key.apply vrf_primitives.U64.Insts.Vrf_primitivesAsconLane self a

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::SecretKey}::evaluate]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.SecretKey.evaluate
  (self : keys.SecretKey) (input : Slice Std.U8) : Result keys.Output := do
  let a ← keys.SecretKey.value self input
  let a1 ← oracle.output input a
  ok a1

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::SecretKey}::prove]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.SecretKey.prove
  (self : keys.SecretKey) (statement : proof.Statement)
  (coins : Array Std.U8 60#usize) :
  Result (core.result.Result proof.Proof error.Error)
  := do
  let pk ← keys.SecretKey.public_key self
  let r ← ring.Ring.selector_for statement.ring pk
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let value ← keys.SecretKey.value self statement.input
    let witness ← circuit.Witness.new self statement.input val
    voleith.prove statement value witness coins
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      proof.Proof (core.convert.FromSame error.Error) residual

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::PublicKey}::BYTES]
    Source: 'designs/d-ring/rust/src/keys.rs' -/
@[global_simps, irreducible] def _root_.ascon_ring_vrf.keys.PublicKey.BYTES : Std.Usize := 40#usize

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::PublicKey}::from_bytes]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.PublicKey.from_bytes
  (bytes : Array Std.U8 40#usize) : Result keys.PublicKey := do
  let s ← lift (Array.to_slice bytes)
  let a ← primitives.bits.read_words 5#usize s 0#usize
  ok a

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::PublicKey}::to_bytes]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.PublicKey.to_bytes
  (self : keys.PublicKey) : Result (Array Std.U8 40#usize) := do
  let bytes := Array.repeat 40#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← lift (Array.to_slice self)
  let s2 ← primitives.bits.write_words s 0#usize s1
  ok (to_slice_mut_back s2)

/-- [ascon_ring_vrf::keys::{ascon_ring_vrf::keys::Output}::as_bytes]:
    Source: 'designs/d-ring/rust/src/keys.rs' -/
def _root_.ascon_ring_vrf.keys.Output.as_bytes
  (self : keys.Output) : Result (Array Std.U8 32#usize) := do
  ok self

/-- [ascon_ring_vrf::proof::{ascon_ring_vrf::proof::Proof}::verify]:
    Source: 'designs/d-ring/rust/src/proof.rs' -/
def _root_.ascon_ring_vrf.proof.Proof.verify
  (self : proof.Proof) (statement : proof.Statement) :
  Result (core.result.Result keys.Output error.Error)
  := do
  let b ← voleith.verify statement self
  if b
  then
    let a ← oracle.output statement.input self.value
    ok (core.result.Result.Ok a)
  else ok (core.result.Result.Err error.Error.InvalidProof)

end ascon_ring_vrf
