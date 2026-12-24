-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.AsconVrf.Types
import VrfRust.AsconVrf.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

variable [X : Ext]

/-- [ascon_vrf::primitives::backend::chosen::{ascon_vrf::primitives::backend::chosen::Block}::bits]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf.primitives.backend.chosen.Block.bits
  (self : primitives.backend.chosen.Block) : Result Std.U128 := do
  ok self

/-- [ascon_vrf::primitives::backend::chosen::{impl core::ops::bit::BitXor<ascon_vrf::primitives::backend::chosen::Block, ascon_vrf::primitives::backend::chosen::Block> for ascon_vrf::primitives::backend::chosen::Block}::bitxor]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
  (self : primitives.backend.chosen.Block)
  (other : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  let i ← lift (self ^^^ other)
  ok i

/-- [ascon_vrf::primitives::backend::chosen::{ascon_vrf::primitives::backend::chosen::Block}::new]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf.primitives.backend.chosen.Block.new
  (bits : Std.U128) : Result primitives.backend.chosen.Block := do
  ok bits

/-- [ascon_vrf::primitives::backend::chosen::field_mul]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf.primitives.backend.chosen.field_mul
  (a : primitives.backend.chosen.Block) (b : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  let i ← vrf_primitives.field.mul a b
  ok i

/-- [ascon_vrf::primitives::backend::chosen::{impl core::ops::bit::BitAnd<ascon_vrf::primitives::backend::chosen::Block, ascon_vrf::primitives::backend::chosen::Block> for ascon_vrf::primitives::backend::chosen::Block}::bitand]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreOpsBitBitAndBlockBlock.bitand
  (self : primitives.backend.chosen.Block)
  (other : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  let i ← lift (self &&& other)
  ok i

/-- [ascon_vrf::primitives::backend::chosen::{impl core::clone::Clone for ascon_vrf::primitives::backend::chosen::Block}::clone]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreCloneClone.clone
  (self : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  ok self

/-- Trait implementation: [ascon_vrf::primitives::backend::chosen::{impl core::clone::Clone for ascon_vrf::primitives::backend::chosen::Block}]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreCloneClone : core.clone.Clone
  primitives.backend.chosen.Block := {
  clone := primitives.backend.chosen.Block.Insts.CoreCloneClone.clone
}

/-- [ascon_vrf::primitives::backend::chosen::{ascon_vrf::primitives::backend::chosen::Block}::swap_halves]:
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
def _root_.ascon_vrf.primitives.backend.chosen.Block.swap_halves
  (self : primitives.backend.chosen.Block) :
  Result primitives.backend.chosen.Block
  := do
  let i ← lift (core.num.U128.rotate_left self 64#u32)
  ok i

/-- Trait implementation: [ascon_vrf::primitives::backend::chosen::{impl core::marker::Copy for ascon_vrf::primitives::backend::chosen::Block}]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreMarkerCopy : core.marker.Copy
  primitives.backend.chosen.Block := {
  cloneInst := primitives.backend.chosen.Block.Insts.CoreCloneClone
}

/-- [ascon_vrf::primitives::backend::chosen::NAME]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[global_simps, irreducible]
def _root_.ascon_vrf.primitives.backend.chosen.NAME : Str := Rust.toStr "portable"

/-- Trait implementation: [ascon_vrf::primitives::backend::chosen::{impl core::ops::bit::BitXor<ascon_vrf::primitives::backend::chosen::Block, ascon_vrf::primitives::backend::chosen::Block> for ascon_vrf::primitives::backend::chosen::Block}]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock :
  core.ops.bit.BitXor primitives.backend.chosen.Block
  primitives.backend.chosen.Block primitives.backend.chosen.Block := {
  bitxor :=
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
}

/-- Trait implementation: [ascon_vrf::primitives::backend::chosen::{impl core::ops::bit::BitAnd<ascon_vrf::primitives::backend::chosen::Block, ascon_vrf::primitives::backend::chosen::Block> for ascon_vrf::primitives::backend::chosen::Block}]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.backend.chosen.Block.Insts.CoreOpsBitBitAndBlockBlock :
  core.ops.bit.BitAnd primitives.backend.chosen.Block
  primitives.backend.chosen.Block primitives.backend.chosen.Block := {
  bitand :=
    primitives.backend.chosen.Block.Insts.CoreOpsBitBitAndBlockBlock.bitand
}

end ascon_vrf
