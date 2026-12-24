-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
import VrfRust.AsconVrf.Funs.PrimitivesBackendPortable
import VrfRust.AsconVrf.Funs.PrimitivesBits
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::primitives::block::{ascon_vrf::primitives::backend::chosen::Block}::BYTES]
    Source: 'designs/d-symmetric/rust/src/primitives/block.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.primitives.block.Block.BYTES : Std.Usize := 16#usize

/-- [ascon_vrf::primitives::block::{ascon_vrf::primitives::backend::chosen::Block}::ZERO]
    Source: 'designs/d-symmetric/rust/src/primitives/block.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.primitives.block.Block.ZERO : Result primitives.backend.chosen.Block :=
  primitives.backend.chosen.Block.new 0#u128

/-- [ascon_vrf::primitives::block::{ascon_vrf::primitives::backend::chosen::Block}::load]:
    Source: 'designs/d-symmetric/rust/src/primitives/block.rs' -/
def _root_.ascon_vrf.primitives.block.Block.load
  (bytes : Slice Std.U8) («at» : Std.Usize) (len : Std.Usize) :
  Result primitives.backend.chosen.Block
  := do
  let i ← primitives.bits.load bytes «at» len
  primitives.backend.chosen.Block.new i

/-- [ascon_vrf::primitives::block::{ascon_vrf::primitives::backend::chosen::Block}::to_bytes]:
    Source: 'designs/d-symmetric/rust/src/primitives/block.rs' -/
def _root_.ascon_vrf.primitives.block.Block.to_bytes
  (self : primitives.backend.chosen.Block) :
  Result (Array Std.U8 16#usize)
  := do
  let i ← primitives.backend.chosen.Block.bits self
  ok (core.num.U128.to_le_bytes i)

/-- [ascon_vrf::primitives::block::{impl core::ops::bit::BitXorAssign<ascon_vrf::primitives::backend::chosen::Block> for ascon_vrf::primitives::backend::chosen::Block}::bitxor_assign]:
    Source: 'designs/d-symmetric/rust/src/primitives/block.rs' -/
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign
  (self : primitives.backend.chosen.Block)
  (other : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor self
    other

/-- Trait implementation: [ascon_vrf::primitives::block::{impl core::ops::bit::BitXorAssign<ascon_vrf::primitives::backend::chosen::Block> for ascon_vrf::primitives::backend::chosen::Block}]
    Source: 'designs/d-symmetric/rust/src/primitives/block.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorAssignBlock :
  core.ops.bit.BitXorAssign primitives.backend.chosen.Block
  primitives.backend.chosen.Block := {
  bitxor_assign :=
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign
}

end ascon_vrf
