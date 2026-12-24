-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
import VrfRust.Primitives.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_vrf

/-- [ascon_ring_vrf::primitives::field::Gf128]
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.field.Gf128 := Std.U128

/-- [ascon_ring_vrf::primitives::bits::Bits]
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.bits.Bits (WORDS : Std.Usize) := Array Std.U64 WORDS

/-- [ascon_ring_vrf::circuit::Witness]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.circuit.Witness := primitives.bits.Bits 19#usize

/-- [ascon_ring_vrf::function::Key]
    Source: 'designs/d-ring/rust/src/function.rs' -/
structure function.Key (L : Type) where
  k1 : L
  k2 : L
  k3 : L

/-- [ascon_ring_vrf::circuit::AffineState]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
structure circuit.AffineState where
  constant : vrf_primitives.ascon.State Std.U64
  k1 : vrf_primitives.ascon.State Std.U64
  k2 : vrf_primitives.ascon.State Std.U64
  k3 : vrf_primitives.ascon.State Std.U64
  k1_and_k2 : vrf_primitives.ascon.State Std.U64

/-- [ascon_ring_vrf::circuit::Constraints]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
structure circuit.Constraints where
  input_1 : circuit.AffineState
  input_11 : circuit.AffineState
  key_1 : circuit.AffineState
  weights : alloc.vec.Vec primitives.field.Gf128
  public_key_weights : Array primitives.field.Gf128 320#usize
  table : alloc.vec.Vec primitives.field.Gf128

/-- [ascon_ring_vrf::keys::PublicKey]
    Source: 'designs/d-ring/rust/src/keys.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.keys.PublicKey := Array Std.U64 5#usize

/-- [ascon_ring_vrf::ring::Ring]
    Source: 'designs/d-ring/rust/src/ring.rs' -/
structure ring.Ring where
  keys : alloc.vec.Vec ascon_ring_vrf.keys.PublicKey
  hash : Array Std.U64 4#usize

/-- [ascon_ring_vrf::params::Suite]
    Source: 'designs/d-ring/rust/src/params.rs' -/
@[discriminant isize]
inductive params.Suite where
| Aes : params.Suite
| Shake : params.Suite

/-- [ascon_ring_vrf::proof::Statement]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
structure proof.Statement where
  suite : params.Suite
  ring : ascon_ring_vrf.ring.Ring
  input : Slice Std.U8
  message : Slice Std.U8

/-- [ascon_ring_vrf::primitives::secret::SecretBuffer]
    Source: 'designs/d-ring/rust/src/primitives/secret.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.primitives.secret.SecretBuffer (T : Type) := alloc.vec.Vec T

/-- [ascon_ring_vrf::circuit::WireLane]
    Source: 'designs/d-ring/rust/src/circuit.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.circuit.WireLane := Array primitives.field.Gf128 64#usize

/-- [ascon_ring_vrf::error::Error]
    Source: 'designs/d-ring/rust/src/error.rs' -/
@[discriminant isize]
inductive error.Error where
| RingSize : Std.Usize → error.Error
| NotInRing : error.Error
| ProofLength : Std.Usize → error.Error
| MalformedProof : error.Error
| InvalidProof : error.Error
| NoChallenge : error.Error

/-- [ascon_ring_vrf::keys::SecretKey]
    Source: 'designs/d-ring/rust/src/keys.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.keys.SecretKey := function.Key Std.U64

/-- [ascon_ring_vrf::keys::Output]
    Source: 'designs/d-ring/rust/src/keys.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.keys.Output := Array Std.U8 32#usize

/-- [ascon_ring_vrf::voleith::vole::TapeSums]
    Source: 'designs/d-ring/rust/src/voleith/vole.rs' -/
structure voleith.vole.TapeSums where
  rows : primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize)
  totals : primitives.secret.SecretBuffer (primitives.bits.Bits 22#usize)

/-- [ascon_ring_vrf::voleith::tree::SeedTree]
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
structure voleith.tree.SeedTree where
  suite : params.Suite
  h0 : Array Std.U64 4#usize
  nodes : primitives.secret.SecretBuffer Std.U128

/-- [ascon_ring_vrf::voleith::tree::Leaf]
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
structure voleith.tree.Leaf where
  commitment : Array Std.U64 4#usize
  tape : primitives.bits.Bits 22#usize

/-- [ascon_ring_vrf::voleith::challenge::Challenge]
    Source: 'designs/d-ring/rust/src/voleith/challenge.rs' -/
@[reducible]
def _root_.ascon_ring_vrf.voleith.challenge.Challenge := Std.U128

/-- [ascon_ring_vrf::voleith::tree::Opening]
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
structure voleith.tree.Opening where
  challenge : voleith.challenge.Challenge
  seeds : alloc.vec.Vec Std.U128
  hidden_commitments : Array (Array Std.U64 4#usize) 11#usize

/-- [ascon_ring_vrf::voleith::masks::Masks]
    Source: 'designs/d-ring/rust/src/voleith/masks.rs' -/
structure voleith.masks.Masks where
  slopes : Array primitives.field.Gf128 12#usize
  intercepts : Array primitives.field.Gf128 12#usize
  garbled : Array Std.U64 312#usize

/-- [ascon_ring_vrf::proof::FirstMessage]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
structure proof.FirstMessage where
  corrections : Array (primitives.bits.Bits 19#usize) 11#usize
  garbled : Array Std.U64 312#usize

/-- [ascon_ring_vrf::proof::Proof]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
structure proof.Proof where
  value : Array Std.U64 5#usize
  salt : Std.U128
  first_message : proof.FirstMessage
  alpha : Array primitives.field.Gf128 4#usize
  polynomial : Array primitives.field.Gf128 8#usize
  opening : voleith.tree.Opening
  counter : Std.U32

end ascon_ring_vrf
