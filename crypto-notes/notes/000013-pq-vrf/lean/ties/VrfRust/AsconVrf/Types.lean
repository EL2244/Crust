-- Written by lean/ties/translate.py from the crate ascon-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
import VrfRust.Primitives.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ascon_vrf

/-- Trait declaration: [core::ops::arith::Add]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Add (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  add : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Mul]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Mul (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  mul : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::AddAssign]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.AddAssign (Self : Type) (Rhs : Type) where
  add_assign : Self → Rhs → Result Self

/-- Trait declaration: [core::ops::bit::BitXor]
    Source: 'core/src/ops/bit.rs' -/
structure core.ops.bit.BitXor (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  bitxor : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::bit::BitXorAssign]
    Source: 'core/src/ops/bit.rs' -/
structure core.ops.bit.BitXorAssign (Self : Type) (Rhs : Type) where
  bitxor_assign : Self → Rhs → Result Self

/-- [ascon_vrf::ascon::commitment::KeyCommitment]
    Source: 'designs/d-symmetric/rust/src/ascon/commitment.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.commitment.KeyCommitment := Array Std.U8 56#usize

/-- [ascon_vrf::ascon::function::Key]
    Source: 'designs/d-symmetric/rust/src/ascon/function.rs' -/
structure ascon.function.Key where
  k1 : Std.U64
  k2 : Std.U64
  k3 : Std.U8

/-- [ascon_vrf::primitives::backend::chosen::Block]
    Source: 'designs/d-symmetric/rust/src/primitives/backend/portable.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.backend.chosen.Block := Std.U128

/-- [ascon_vrf::ascon::constraints::MaskedState]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
structure ascon.constraints.MaskedState where
  masked : vrf_primitives.ascon.State Std.U64
  matrix : alloc.vec.Vec (Array Std.U64 4#usize)

/-- [ascon_vrf::ascon::constraints::KeyedLayer]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
structure ascon.constraints.KeyedLayer where
  constant : vrf_primitives.ascon.State Std.U64
  coefficients : Array (vrf_primitives.ascon.State Std.U64) 4#usize

/-- [ascon_vrf::ascon::constraints::RoundConstraints]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
structure ascon.constraints.RoundConstraints where
  value_start : ascon.constraints.KeyedLayer
  value_end : ascon.constraints.KeyedLayer
  commitment_start : ascon.constraints.KeyedLayer
  commitment_end : ascon.constraints.MaskedState

/-- [ascon_vrf::ascon::statement::Statement]
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
structure ascon.statement.Statement where
  commitment : ascon.commitment.KeyCommitment
  input : Slice Std.U8
  value : Array Std.U8 40#usize

/-- [ascon_vrf::ascon::constraints::Layer]
    Source: 'designs/d-symmetric/rust/src/ascon/constraints.rs' -/
@[discriminant isize]
inductive ascon.constraints.Layer where
| First : ascon.constraints.Layer
| Last : ascon.constraints.Layer

/-- [ascon_vrf::primitives::field::Gf128]
    Source: 'designs/d-symmetric/rust/src/primitives/field.rs' -/
@[reducible]
def _root_.ascon_vrf.primitives.field.Gf128 := primitives.backend.chosen.Block

/-- [ascon_vrf::ascon::wires::Wires]
    Source: 'designs/d-symmetric/rust/src/ascon/wires.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.wires.Wires := Array primitives.field.Gf128 64#usize

/-- [ascon_vrf::ascon::statement::WitnessBits]
    Source: 'designs/d-symmetric/rust/src/ascon/statement.rs' -/
@[reducible]
def _root_.ascon_vrf.ascon.statement.WitnessBits := Array Std.U128 7#usize

/-- [ascon_vrf::error::Error]
    Source: 'designs/d-symmetric/rust/src/error.rs' -/
@[discriminant isize]
inductive error.Error where
| Length : Std.Usize → Std.Usize → error.Error
| MalformedChallenge : error.Error
| InvalidProof : error.Error

/-- [ascon_vrf::lean::params::Params]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[discriminant isize]
inductive lean.params.Params where
| Recommended : lean.params.Params
| Fast : lean.params.Params
| Slow : lean.params.Params

/-- [ascon_vrf::lean::degree_check::Polynomial]
    Source: 'designs/d-symmetric/rust/src/lean/degree_check.rs' -/
structure lean.degree_check.Polynomial where
  coefficients : Array primitives.field.Gf128 8#usize
  constant : primitives.field.Gf128

/-- [ascon_vrf::lean::transcript::Transcript]
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.transcript.Transcript := Array Std.U8 32#usize

/-- [ascon_vrf::lean::line_check::Lines]
    Source: 'designs/d-symmetric/rust/src/lean/line_check.rs' -/
structure lean.line_check.Lines where
  slopes : Array primitives.field.Gf128 4#usize
  intercepts : Array primitives.field.Gf128 4#usize

/-- [ascon_vrf::lean::vole::Share]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
structure lean.vole.Share where
  witness : ascon.statement.WitnessBits
  masks : Array Std.U32 12#usize

/-- [ascon_vrf::lean::params::TreeShape]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
structure lean.params.TreeShape where
  index : Std.Usize
  depth : Std.Usize
  first_bit : Std.Usize

/-- [ascon_vrf::lean::salt::Salt]
    Source: 'designs/d-symmetric/rust/src/lean/salt.rs' -/
structure lean.salt.Salt where
  bytes : Array Std.U8 32#usize
  keys : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize

/-- [ascon_vrf::lean::masks::LabelHash]
    Source: 'designs/d-symmetric/rust/src/lean/masks.rs' -/
structure lean.masks.LabelHash where
  first : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize
  second : vrf_primitives.aes.Aes primitives.backend.chosen.Block 11#usize

/-- [ascon_vrf::lean::params::Challenge]
    Source: 'designs/d-symmetric/rust/src/lean/params.rs' -/
@[reducible]
def _root_.ascon_vrf.lean.params.Challenge := Std.U128

/-- [ascon_vrf::lean::proof::Proof]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
structure lean.proof.Proof where
  params : lean.params.Params
  bytes : alloc.vec.Vec Std.U8

/-- [ascon_vrf::lean::proof::Layout]
    Source: 'designs/d-symmetric/rust/src/lean/proof.rs' -/
structure lean.proof.Layout where
  garbled : Std.Usize
  slopes : Std.Usize
  coefficients : Std.Usize
  seeds : Std.Usize
  commitments : Std.Usize
  challenge : Std.Usize
  counter : Std.Usize

/-- [ascon_vrf::lean::vole::Vole]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
structure lean.vole.Vole where
  digest : Array Std.U8 256#usize
  rows : alloc.vec.Vec lean.vole.Share

/-- [ascon_vrf::lean::vole::LeafHash]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
structure lean.vole.LeafHash where
  commitment_bytes : Std.Usize
  depth : Std.Usize
  ciphers : alloc.vec.Vec (vrf_primitives.aes.Aes
    primitives.backend.chosen.Block 11#usize)

/-- [ascon_vrf::lean::vole::IndexedSums]
    Source: 'designs/d-symmetric/rust/src/lean/vole.rs' -/
structure lean.vole.IndexedSums where
  by_position : Array primitives.backend.chosen.Block 64#usize
  by_batch : alloc.vec.Vec primitives.backend.chosen.Block

/-- [ascon_vrf::lean::transcript::Puzzle]
    Source: 'designs/d-symmetric/rust/src/lean/transcript.rs' -/
structure lean.transcript.Puzzle where
  params : lean.params.Params
  hash : Array Std.U8 32#usize
  cipher : vrf_primitives.aes.Aes primitives.backend.chosen.Block 15#usize

/-- [ascon_vrf::vrf::PublicKey]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.PublicKey := ascon.commitment.KeyCommitment

/-- [ascon_vrf::vrf::SecretKey]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
structure vrf.SecretKey where
  key : ascon.function.Key
  public_key : vrf.PublicKey

/-- [ascon_vrf::vrf::Output]
    Source: 'designs/d-symmetric/rust/src/vrf.rs' -/
@[reducible]
def _root_.ascon_vrf.vrf.Output := Array Std.U8 32#usize

end ascon_vrf
