-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrfHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf_hash

/-- [lattice_vrf::hash::NAME]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.lattice_vrf_hash.hash.NAME : Array Std.U8 9#usize :=
  Array.make 9#usize [
    70#u8, 97#u8, 110#u8, 79#u8, 117#u8, 116#u8, 86#u8, 82#u8, 70#u8
    ]

/-- [lattice_vrf::hash::CATEGORY]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.CATEGORY : Std.U8 := 1#u8

/-- [lattice_vrf::hash::SHARED_MATRIX]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.SHARED_MATRIX : Std.U8 := 0#u8

/-- [lattice_vrf::hash::SECRETS]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.SECRETS : Std.U8 := 1#u8

/-- [lattice_vrf::hash::BINDING_MATRIX]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.BINDING_MATRIX : Std.U8 := 2#u8

/-- [lattice_vrf::hash::KEYED]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.KEYED : Std.U8 := 3#u8

/-- [lattice_vrf::hash::INPUT]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.INPUT : Std.U8 := 0#u8

/-- [lattice_vrf::hash::CHALLENGE]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.CHALLENGE : Std.U8 := 1#u8

/-- [lattice_vrf::hash::OUTPUT]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.OUTPUT : Std.U8 := 2#u8

/-- [lattice_vrf::hash::COINS]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf_hash.hash.COINS : Std.U8 := 3#u8

/-- [lattice_vrf::hash::{lattice_vrf::hash::Stream}::fill]:
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
def _root_.lattice_vrf_hash.hash.Stream.fill
  (self : hash.Stream) (out : Slice Std.U8) :
  Result (hash.Stream × (Slice Std.U8))
  := do
  let (s, out1) ← vrf_primitives.keccak.Stream.squeeze self out
  ok (s, out1)

/-- [lattice_vrf::hash::sponge]:
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
def _root_.lattice_vrf_hash.hash.sponge (tag : Std.U8) : Result vrf_primitives.keccak.Xof := do
  let x ← vrf_primitives.keccak.Xof.shake128
  let s ← lift (Array.to_slice hash.NAME)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ hash.CATEGORY, tag ]))
  vrf_primitives.keccak.Xof.with x1 s1

/-- [lattice_vrf::hash::xof]:
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
def _root_.lattice_vrf_hash.hash.xof (tag : Std.U8) (data : Slice Std.U8) : Result hash.Stream := do
  let x ← hash.sponge tag
  let x1 ← vrf_primitives.keccak.Xof.with x data
  let s ← vrf_primitives.keccak.Xof.finish x1
  ok s

/-- [lattice_vrf::hash::{impl core::clone::Clone for lattice_vrf::hash::KeyHash}::clone]:
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
def _root_.lattice_vrf_hash.hash.KeyHash.Insts.CoreCloneClone.clone
  (self : hash.KeyHash) : Result hash.KeyHash := do
  let x ← vrf_primitives.keccak.Xof.Insts.CoreCloneClone.clone self
  ok x

/-- Trait implementation: [lattice_vrf::hash::{impl core::clone::Clone for lattice_vrf::hash::KeyHash}]
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
@[reducible]
def _root_.lattice_vrf_hash.hash.KeyHash.Insts.CoreCloneClone : core.clone.Clone hash.KeyHash := {
  clone := hash.KeyHash.Insts.CoreCloneClone.clone
}

/-- [lattice_vrf::hash::{lattice_vrf::hash::KeyHash}::new]:
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
def _root_.lattice_vrf_hash.hash.KeyHash.new (public_key : Slice Std.U8) : Result hash.KeyHash := do
  let x ← hash.sponge hash.KEYED
  let x1 ← vrf_primitives.keccak.Xof.with x public_key
  ok x1

/-- [lattice_vrf::hash::{lattice_vrf::hash::KeyHash}::with_input]:
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
def _root_.lattice_vrf_hash.hash.KeyHash.with_input
  (self : hash.KeyHash) (input : Slice Std.U8) : Result hash.InputHash := do
  let i := Slice.len input
  let i1 ← lift (UScalar.cast .U64 i)
  let length ← lift (core.num.U64.to_le_bytes i1)
  let x ← vrf_primitives.keccak.Xof.Insts.CoreCloneClone.clone self
  let s ← lift (Array.to_slice length)
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let x2 ← vrf_primitives.keccak.Xof.with x1 input
  ok x2

/-- [lattice_vrf::hash::{lattice_vrf::hash::InputHash}::stream]:
    Source: 'designs/d-lattice/rust/src/hash.rs' -/
def _root_.lattice_vrf_hash.hash.InputHash.stream
  (self : hash.InputHash) (tag : Std.U8) (data : Slice Std.U8) :
  Result hash.Stream
  := do
  let x ← vrf_primitives.keccak.Xof.Insts.CoreCloneClone.clone self
  let s ← lift (Array.to_slice (Array.make 1#usize [ tag ]))
  let x1 ← vrf_primitives.keccak.Xof.with x s
  let x2 ← vrf_primitives.keccak.Xof.with x1 data
  let s1 ← vrf_primitives.keccak.Xof.finish x2
  ok s1

end lattice_vrf_hash
