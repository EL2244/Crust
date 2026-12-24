-- Written by lean/ties/translate.py from the crate ascon-ring-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
import VrfRust.Primitives.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_ring_hash

/-- [ascon_ring_vrf::backend::Keccak]
    Source: 'designs/d-ring/rust/src/backend/mod.rs' -/
@[reducible]
def _root_.ascon_ring_hash.backend.Keccak := Unit

/-- [ascon_ring_vrf::keys::PublicKey]
    Source: 'designs/d-ring/rust/src/keys.rs' -/
@[reducible]
def _root_.ascon_ring_hash.keys.PublicKey := Array Std.U64 5#usize

/-- [ascon_ring_vrf::ring::Ring]
    Source: 'designs/d-ring/rust/src/ring.rs' -/
structure ring.Ring where
  keys : alloc.vec.Vec ascon_ring_hash.keys.PublicKey
  hash : Array Std.U64 4#usize

/-- [ascon_ring_vrf::params::Suite]
    Source: 'designs/d-ring/rust/src/params.rs' -/
inductive params.Suite where
| Aes : params.Suite
| Shake : params.Suite
def _root_.ascon_ring_hash.params.Suite.read_discriminant (x : params.Suite) : Std.Isize :=
  match x with
  | params.Suite.Aes .. => 0#isize
  | params.Suite.Shake .. => 1#isize
instance params.Suite.discriminant : Discriminant (params.Suite) Std.Isize := ⟨params.Suite.read_discriminant⟩

/-- [ascon_ring_vrf::proof::Statement]
    Source: 'designs/d-ring/rust/src/proof.rs' -/
structure proof.Statement where
  suite : params.Suite
  ring : ascon_ring_hash.ring.Ring
  input : Slice Std.U8
  message : Slice Std.U8

/-- [ascon_ring_vrf::primitives::bits::Bits]
    Source: 'designs/d-ring/rust/src/primitives/bits.rs' -/
@[reducible]
def _root_.ascon_ring_hash.primitives.bits.Bits (WORDS : Std.Usize) := Array Std.U64 WORDS

/-- [ascon_ring_vrf::voleith::tree::Leaf]
    Source: 'designs/d-ring/rust/src/voleith/tree.rs' -/
structure voleith.tree.Leaf where
  commitment : Array Std.U64 4#usize
  tape : primitives.bits.Bits 22#usize

/-- [ascon_ring_vrf::primitives::field::Gf128]
    Source: 'designs/d-ring/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_ring_hash.primitives.field.Gf128 := Std.U128

end ascon_ring_hash
