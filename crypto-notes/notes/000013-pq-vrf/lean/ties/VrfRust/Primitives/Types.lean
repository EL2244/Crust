-- Written by lean/ties/translate.py from the crate vrf-primitives. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace vrf_primitives

/-- Trait declaration: [vrf_primitives::aes::Block]
    Source: 'code/primitives/src/aes.rs' -/
structure aes.Block (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  from_bits : Std.U128 → Result Self
  to_bits : Self → Result Std.U128
  xor : Self → Self → Result Self
  round : Slice Self → Self → Result (Slice Self)
  last_round : Slice Self → Self → Result (Slice Self)

/-- [vrf_primitives::aes::Aes]
    Source: 'code/primitives/src/aes.rs' -/
@[reducible]
def _root_.vrf_primitives.aes.Aes (B : Type) (KEYS : Std.Usize) := Array B KEYS

/-- Trait declaration: [vrf_primitives::ascon::Lane]
    Source: 'code/primitives/src/ascon.rs' -/
structure ascon.Lane (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  from_bits : Std.U64 → Result Self
  xor : Self → Self → Result Self
  and : Self → Self → Result Self
  not : Self → Result Self
  add_rotations : Self → Std.U32 → Std.U32 → Result Self

/-- [vrf_primitives::ascon::State]
    Source: 'code/primitives/src/ascon.rs' -/
@[reducible]
def _root_.vrf_primitives.ascon.State (L : Type) := Array L 5#usize

/-- [vrf_primitives::field::Unreduced]
    Source: 'code/primitives/src/field.rs' -/
structure field.Unreduced where
  low : Std.U128
  middle : Std.U128
  high : Std.U128

/-- [vrf_primitives::keccak::Xof]
    Source: 'code/primitives/src/keccak.rs' -/
structure keccak.Xof where
  state : Array Std.U64 25#usize
  rate : Std.Usize
  pos : Std.Usize

/-- [vrf_primitives::keccak::Stream]
    Source: 'code/primitives/src/keccak.rs' -/
structure keccak.Stream where
  state : Array Std.U64 25#usize
  rate : Std.Usize
  pos : Std.Usize

/-- [vrf_primitives::keccak8::States]
    Source: 'code/primitives/src/keccak8.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak8.States := Array (Array Std.U64 8#usize) 25#usize

/-- Trait declaration: [vrf_primitives::keccak8::Permute]
    Source: 'code/primitives/src/keccak8.rs' -/
structure keccak8.Permute (Self : Type) where
  permute : keccak8.States → Result keccak8.States

/-- [vrf_primitives::keccak8::Portable]
    Source: 'code/primitives/src/keccak8.rs' -/
@[reducible]
def _root_.vrf_primitives.keccak8.Portable := Unit

/-- [vrf_primitives::keccak8::Xof8]
    Source: 'code/primitives/src/keccak8.rs' -/
structure keccak8.Xof8 where
  states : keccak8.States
  pos : Std.Usize

/-- [vrf_primitives::keccak8::Stream8]
    Source: 'code/primitives/src/keccak8.rs' -/
structure keccak8.Stream8 where
  states : keccak8.States
  pos : Std.Usize

end vrf_primitives
