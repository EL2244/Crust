-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Types
import VrfRust.LatticeVrf.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- Trait declaration: [core::ops::arith::Add]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Add (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  add : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Sub]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Sub (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  sub : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Mul]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Mul (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  mul : Self → Rhs → Result Self_Output

/-- [lattice_vrf::ring::field::Fq]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.field.Fq := Std.I64

/-- [lattice_vrf::ring::ntt::Tile]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.ntt.Tile := Array ring.field.Fq 4#usize

/-- [lattice_vrf::ring::ntt::Spectra]
    Source: 'designs/d-lattice/rust/src/ring/ntt.rs' -/
structure ring.ntt.Spectra where
  rank : Std.Usize
  tiles : alloc.vec.Vec ring.ntt.Tile

/-- [lattice_vrf::ring::Matrix]
    Source: 'designs/d-lattice/rust/src/ring.rs' -/
structure ring.Matrix where
  rows : alloc.vec.Vec ring.ntt.Spectra

/-- [lattice_vrf::u256::U256]
    Source: 'designs/d-lattice/rust/src/u256.rs' -/
structure u256.U256 where
  high : Std.U128
  low : Std.U128

/-- [lattice_vrf::claim::Claim]
    Source: 'designs/d-lattice/rust/src/claim.rs' -/
structure claim.Claim where
  bytes : alloc.vec.Vec Std.U8
  centres : Array u256.U256 4#usize

/-- [lattice_vrf::error::Error]
    Source: 'designs/d-lattice/rust/src/error.rs' -/
@[discriminant isize]
inductive error.Error where
| KeyLength : error.Error
| KeyRange : error.Error
| ProofLength : error.Error
| UnclearClaim : error.Error
| BodyEncoding : error.Error
| ChallengeMismatch : error.Error
| ProvingFailed : error.Error

/-- [lattice_vrf::coder::Decoder]
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
structure coder.Decoder where
  digits : Array Std.U16 426#usize

/-- [lattice_vrf::coder::Interval]
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
structure coder.Interval where
  start : Std.U32
  frequency : Std.U32

/-- [lattice_vrf::coder::Encoder]
    Source: 'designs/d-lattice/rust/src/coder.rs' -/
structure coder.Encoder where
  symbols : alloc.vec.Vec coder.Interval

/-- [lattice_vrf::ct::Choice]
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
@[reducible]
def _root_.lattice_vrf.ct.Choice := Std.I64

/-- [lattice_vrf::ct::RangeChecks]
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
structure ct.RangeChecks where
  slack : Std.I32

/-- [lattice_vrf::params::FanLayer]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
structure params.FanLayer where
  number : Std.Usize
  radix : Std.Usize
  stride : Std.Usize

/-- [lattice_vrf::keys::PublicKey]
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
structure keys.PublicKey where
  bytes : alloc.vec.Vec Std.U8
  t : alloc.vec.Vec ring.Matrix
  binding : ring.Matrix
  hash : lattice_vrf.hash.KeyHash

/-- [lattice_vrf::ring::field::Constant]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
structure ring.field.Constant where
  value : Std.I64
  ratio : Std.I64

/-- [lattice_vrf::ring::field::Accumulator]
    Source: 'designs/d-lattice/rust/src/ring/field.rs' -/
@[reducible]
def _root_.lattice_vrf.ring.field.Accumulator := Std.I128

/-- [lattice_vrf::expand::message::FirstMessage]
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
structure expand.message.FirstMessage where
  bytes : alloc.vec.Vec Std.U8
  guard_passed : ct.Choice

/-- [lattice_vrf::function::HashedInput]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
structure function.HashedInput where
  hash : lattice_vrf.hash.InputHash
  b : alloc.vec.Vec (Array (Array Std.I32 256#usize) 8#usize)

/-- [lattice_vrf::expand::message::Challenge]
    Source: 'designs/d-lattice/rust/src/expand/message.rs' -/
@[reducible]
def _root_.lattice_vrf.expand.message.Challenge := Array Std.U8 16#usize

/-- [lattice_vrf::params::StretchLayer]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
structure params.StretchLayer where
  number : Std.Usize
  modulus_bits : Std.U32
  base_bits : Std.U32
  digits : Std.U32
  mask_factor : Std.I32
  hint_step : Std.I32

/-- Trait declaration: [lattice_vrf::expand::stretch::Cut]
    Source: 'designs/d-lattice/rust/src/expand/stretch.rs' -/
structure expand.stretch.Cut (Self : Type) where
  cut : Self → params.StretchLayer → Std.Usize → Std.U32 → Slice (Array Std.I32
    256#usize) → Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × Self)

/-- [lattice_vrf::expand::Response]
    Source: 'designs/d-lattice/rust/src/expand.rs' -/
structure expand.Response where
  c : Array Std.I32 256#usize
  z : alloc.vec.Vec (Array Std.I32 256#usize)

/-- [lattice_vrf::function::Output]
    Source: 'designs/d-lattice/rust/src/function.rs' -/
@[reducible]
def _root_.lattice_vrf.function.Output := Array Std.U8 32#usize

/-- [lattice_vrf::prove::state::Masks]
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.state.Masks :=
  Array (alloc.vec.Vec (Array Std.I32 256#usize)) 2#usize

/-- [lattice_vrf::prove::state::State]
    Source: 'designs/d-lattice/rust/src/prove/state.rs' -/
structure prove.state.State where
  response : expand.Response
  masks : prove.state.Masks

/-- [lattice_vrf::keys::SecretKey]
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
structure keys.SecretKey where
  seed : Array Std.U8 32#usize
  k : alloc.vec.Vec (Array Std.I32 256#usize)
  movement : prove.state.State
  «public» : keys.PublicKey

/-- [lattice_vrf::params::Shape]
    Source: 'designs/d-lattice/rust/src/params.rs' -/
structure params.Shape where
  rows : Std.Usize
  columns : Std.Usize
  modulus : Std.I64
  bits : Std.Usize

/-- [lattice_vrf::keys::Secrets]
    Source: 'designs/d-lattice/rust/src/keys.rs' -/
structure keys.Secrets where
  s : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))
  e : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))

/-- [lattice_vrf::prove::walk::Fraction]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
@[reducible]
def _root_.lattice_vrf.prove.walk.Fraction := Std.U128

/-- [lattice_vrf::prove::walk::Odds]
    Source: 'designs/d-lattice/rust/src/prove/walk.rs' -/
structure prove.walk.Odds where
  away : prove.walk.Fraction
  back : prove.walk.Fraction
  total : prove.walk.Fraction

/-- [lattice_vrf::prove::Dropped]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
@[discriminant isize]
inductive prove.Dropped where
| Walk : prove.Dropped
| Bound : prove.Dropped
| Guard : prove.Dropped
| Code : prove.Dropped

/-- [lattice_vrf::verify::Proof]
    Source: 'designs/d-lattice/rust/src/verify.rs' -/
structure verify.Proof where
  body : Array Std.U8 852#usize
  claim : lattice_vrf.claim.Claim

/-- [lattice_vrf::prove::Hinting]
    Source: 'designs/d-lattice/rust/src/prove.rs' -/
structure prove.Hinting where
  masks : prove.state.Masks
  encoder : coder.Encoder
  hints_suffice : Bool

end lattice_vrf
