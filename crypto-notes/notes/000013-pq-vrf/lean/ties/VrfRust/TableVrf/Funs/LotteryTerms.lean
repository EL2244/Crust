-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import Rust.Std.Extra.TrailingZeros
import VrfRust.TableVrf.Funs.Chains
import VrfRust.TableVrf.Funs.LotteryFraction
import VrfRust.TableVrf.Funs.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::cap]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.impl.cap
  (self : lottery.terms.Terms) : Result lottery.terms.Rate := do
  ok self.cap

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::shape]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.impl.shape
  (self : lottery.terms.Terms) : Result lottery.terms.Shape := do
  ok self.shape

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Rate}::complement]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Rate.complement
  (self : lottery.terms.Rate) : Result lottery.fraction.Fraction := do
  let i ← self.denominator - self.numerator
  lottery.fraction.Fraction.from_ratio i self.denominator

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::has_long_epochs]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.has_long_epochs
  (self : lottery.terms.Terms) : Result Bool := do
  let i ← lift (core.convert.num.FromU64U32.from self.shape.epoch_slots)
  let i1 ← lift (core.convert.num.FromU64U32.from self.cap.numerator)
  let i2 ← i * i1
  let i3 ← lift (core.convert.num.FromU64U32.from self.cap.denominator)
  ok (i2 >= i3)

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::windows_per_chain]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.windows_per_chain
  (self : lottery.terms.Terms) : Result Std.U32 := do
  let i ← types.SLOTS
  let i1 ← i / self.shape.window_slots
  i1 / self.shape.chains

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::position]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.position
  (self : lottery.terms.Terms) (window : Std.U32) (spent : Std.U32) :
  Result chains.Position
  := do
  let windows ← lottery.terms.Terms.windows_per_chain self
  let i ← window / windows
  let i1 ← window % windows
  let i2 ← i1 * self.shape.positions
  let i3 ← i2 + spent
  let i4 ← i3 + 1#u32
  ok { chain := i, step := i4 }

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::epoch_of]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.epoch_of
  (self : lottery.terms.Terms) (slot : Std.U32) : Result Std.U32 := do
  let i ← core.num.U32.trailing_zeros self.shape.epoch_slots
  slot >>> i

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::chain_length]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.chain_length
  (self : lottery.terms.Terms) : Result Std.U32 := do
  let i ← lottery.terms.Terms.windows_per_chain self
  i * self.shape.positions

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::window_of]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.window_of
  (self : lottery.terms.Terms) (slot : Std.U32) : Result Std.U32 := do
  let i ← core.num.U32.trailing_zeros self.shape.window_slots
  slot >>> i

/-- [table_vrf::lottery::terms::{impl core::clone::Clone for table_vrf::lottery::terms::Terms}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.Insts.CoreCloneClone.clone
  (self : lottery.terms.Terms) : Result lottery.terms.Terms := do
  ok self

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Rate}::divide]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Rate.divide
  (self : lottery.terms.Rate) (other : lottery.terms.Rate) :
  Result (Std.U64 × Std.U64)
  := do
  let i ← lift (core.convert.num.FromU64U32.from self.numerator)
  let i1 ← lift (core.convert.num.FromU64U32.from other.denominator)
  let i2 ← i * i1
  let i3 ← lift (core.convert.num.FromU64U32.from other.numerator)
  let i4 ← lift (core.convert.num.FromU64U32.from self.denominator)
  let i5 ← i3 * i4
  ok (i2, i5)

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::threshold]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.threshold
  (self : lottery.terms.Terms) (rate : lottery.terms.Rate) :
  Result (core.result.Result lottery.terms.Threshold error.Error)
  := do
  let (numerator, denominator) ← lottery.terms.Rate.divide rate self.cap
  if numerator > denominator
  then ok (core.result.Result.Err error.Error.RateAboveCap)
  else ok (core.result.Result.Ok { numerator, denominator })

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Threshold}::admits]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Threshold.admits
  (self : lottery.terms.Threshold) (y : types.Output) : Result Bool := do
  let f ← lottery.fraction.Fraction.from_node y
  let i ← lottery.fraction.Fraction.floor_times f self.denominator
  ok (i < self.numerator)

/-- [table_vrf::lottery::terms::{impl core::clone::Clone for table_vrf::lottery::terms::Rate}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Rate.Insts.CoreCloneClone.clone
  (self : lottery.terms.Rate) : Result lottery.terms.Rate := do
  ok self

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::clone::Clone for table_vrf::lottery::terms::Rate}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Rate.Insts.CoreCloneClone : core.clone.Clone
  lottery.terms.Rate := {
  clone := lottery.terms.Rate.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::marker::Copy for table_vrf::lottery::terms::Rate}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Rate.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.terms.Rate := {
  cloneInst := lottery.terms.Rate.Insts.CoreCloneClone
}

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Rate}::ONE_IN_A_THOUSAND]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.Rate.ONE_IN_A_THOUSAND : lottery.terms.Rate :=
  { numerator := 1#u32, denominator := 1000#u32 }

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Rate}::new]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Rate.new
  (numerator : Std.U32) (denominator : Std.U32) :
  Result (core.result.Result lottery.terms.Rate error.Error)
  := do
  if denominator = 0#u32
  then ok (core.result.Result.Err error.Error.InvalidRate)
  else
    if numerator > denominator
    then ok (core.result.Result.Err error.Error.InvalidRate)
    else ok (core.result.Result.Ok { numerator, denominator })

/-- [table_vrf::lottery::terms::{impl core::cmp::PartialEq<table_vrf::lottery::terms::Rate> for table_vrf::lottery::terms::Rate}::eq]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Rate.Insts.CoreCmpPartialEqRate.eq
  (self : lottery.terms.Rate) (other : lottery.terms.Rate) : Result Bool := do
  let (numerator, denominator) ← lottery.terms.Rate.divide self other
  ok (numerator = denominator)

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::cmp::PartialEq<table_vrf::lottery::terms::Rate> for table_vrf::lottery::terms::Rate}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
impl_def lottery.terms.Rate.Insts.CoreCmpPartialEqRate : core.cmp.PartialEq
  lottery.terms.Rate lottery.terms.Rate := {
  eq := lottery.terms.Rate.Insts.CoreCmpPartialEqRate.eq
  ne := core.cmp.PartialEq.ne.trait_default
    lottery.terms.Rate.Insts.CoreCmpPartialEqRate
}

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::cmp::Eq for table_vrf::lottery::terms::Rate}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
impl_def lottery.terms.Rate.Insts.CoreCmpEq : core.cmp.Eq lottery.terms.Rate
  := {
  partialEqInst := lottery.terms.Rate.Insts.CoreCmpPartialEqRate
  assert_fields_are_eq := core.cmp.Eq.assert_fields_are_eq.trait_default
    lottery.terms.Rate.Insts.CoreCmpEq
}

/-- [table_vrf::lottery::terms::{impl core::clone::Clone for table_vrf::lottery::terms::Shape}::clone]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Shape.Insts.CoreCloneClone.clone
  (self : lottery.terms.Shape) : Result lottery.terms.Shape := do
  ok self

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::clone::Clone for table_vrf::lottery::terms::Shape}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Shape.Insts.CoreCloneClone : core.clone.Clone
  lottery.terms.Shape := {
  clone := lottery.terms.Shape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::marker::Copy for table_vrf::lottery::terms::Shape}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Shape.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.terms.Shape := {
  cloneInst := lottery.terms.Shape.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::marker::StructuralPartialEq for table_vrf::lottery::terms::Shape}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Shape.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq lottery.terms.Shape := {
}

/-- [table_vrf::lottery::terms::{impl core::cmp::PartialEq<table_vrf::lottery::terms::Shape> for table_vrf::lottery::terms::Shape}::eq]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Shape.Insts.CoreCmpPartialEqShape.eq
  (self : lottery.terms.Shape) (other : lottery.terms.Shape) :
  Result Bool
  := do
  if self.window_slots = other.window_slots
  then
    if self.epoch_slots = other.epoch_slots
    then
      if self.positions = other.positions
      then ok (self.chains = other.chains)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::cmp::PartialEq<table_vrf::lottery::terms::Shape> for table_vrf::lottery::terms::Shape}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
impl_def lottery.terms.Shape.Insts.CoreCmpPartialEqShape : core.cmp.PartialEq
  lottery.terms.Shape lottery.terms.Shape := {
  eq := lottery.terms.Shape.Insts.CoreCmpPartialEqShape.eq
  ne := core.cmp.PartialEq.ne.trait_default
    lottery.terms.Shape.Insts.CoreCmpPartialEqShape
}

/-- [table_vrf::lottery::terms::{impl core::cmp::Eq for table_vrf::lottery::terms::Shape}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Shape.Insts.CoreCmpEq.assert_fields_are_eq
  (self : lottery.terms.Shape) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::cmp::Eq for table_vrf::lottery::terms::Shape}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Shape.Insts.CoreCmpEq : core.cmp.Eq lottery.terms.Shape := {
  partialEqInst := lottery.terms.Shape.Insts.CoreCmpPartialEqShape
  assert_fields_are_eq :=
    lottery.terms.Shape.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::lottery::terms::BAD_WINDOW]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.BAD_WINDOW : error.Error :=
  error.Error.InvalidTerms (Rust.toStr "a window must divide the slots")

/-- [table_vrf::lottery::terms::BAD_EPOCH]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.BAD_EPOCH : error.Error :=
  error.Error.InvalidTerms (Rust.toStr "an epoch must divide a window")

/-- [table_vrf::lottery::terms::BAD_CHAINS]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.BAD_CHAINS : error.Error :=
  error.Error.InvalidTerms (Rust.toStr
    "the number of chains must divide the number of windows")

/-- [table_vrf::lottery::terms::BAD_POSITIONS]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.BAD_POSITIONS : error.Error :=
  error.Error.InvalidTerms (Rust.toStr
    "a window must have at least one position, and at most one for each slot")

/-- [table_vrf::lottery::terms::BAD_CAP]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.BAD_CAP : error.Error :=
  error.Error.InvalidTerms (Rust.toStr "the cap must be above zero and below one")

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::clone::Clone for table_vrf::lottery::terms::Terms}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Terms.Insts.CoreCloneClone : core.clone.Clone
  lottery.terms.Terms := {
  clone := lottery.terms.Terms.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::marker::Copy for table_vrf::lottery::terms::Terms}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Terms.Insts.CoreMarkerCopy : core.marker.Copy
  lottery.terms.Terms := {
  cloneInst := lottery.terms.Terms.Insts.CoreCloneClone
}

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::marker::StructuralPartialEq for table_vrf::lottery::terms::Terms}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Terms.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq lottery.terms.Terms := {
}

/-- [table_vrf::lottery::terms::{impl core::cmp::PartialEq<table_vrf::lottery::terms::Terms> for table_vrf::lottery::terms::Terms}::eq]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.Insts.CoreCmpPartialEqTerms.eq
  (self : lottery.terms.Terms) (other : lottery.terms.Terms) :
  Result Bool
  := do
  let b ←
    lottery.terms.Shape.Insts.CoreCmpPartialEqShape.eq self.shape other.shape
  if b
  then lottery.terms.Rate.Insts.CoreCmpPartialEqRate.eq self.cap other.cap
  else ok false

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::cmp::PartialEq<table_vrf::lottery::terms::Terms> for table_vrf::lottery::terms::Terms}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
impl_def lottery.terms.Terms.Insts.CoreCmpPartialEqTerms : core.cmp.PartialEq
  lottery.terms.Terms lottery.terms.Terms := {
  eq := lottery.terms.Terms.Insts.CoreCmpPartialEqTerms.eq
  ne := core.cmp.PartialEq.ne.trait_default
    lottery.terms.Terms.Insts.CoreCmpPartialEqTerms
}

/-- [table_vrf::lottery::terms::{impl core::cmp::Eq for table_vrf::lottery::terms::Terms}::assert_fields_are_eq]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.Insts.CoreCmpEq.assert_fields_are_eq
  (self : lottery.terms.Terms) : Result Unit := do
  ok ()

/-- Trait implementation: [table_vrf::lottery::terms::{impl core::cmp::Eq for table_vrf::lottery::terms::Terms}]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[reducible]
def _root_.table_vrf.lottery.terms.Terms.Insts.CoreCmpEq : core.cmp.Eq lottery.terms.Terms := {
  partialEqInst := lottery.terms.Terms.Insts.CoreCmpPartialEqTerms
  assert_fields_are_eq :=
    lottery.terms.Terms.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::ONE_BEACON]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.Terms.ONE_BEACON : Result lottery.terms.Terms := do
  let i ← types.SLOTS
  let i1 ← types.SLOTS
  ok
    {
      shape :=
        {
          window_slots := i,
          epoch_slots := i1,
          positions := 1498#u32,
          chains := 1#u32
        },
      cap := lottery.terms.Rate.ONE_IN_A_THOUSAND
    }

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::PER_SLOT_ONE_CHAIN]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.Terms.PER_SLOT_ONE_CHAIN : lottery.terms.Terms :=
  {
    shape :=
      {
        window_slots := 8192#u32,
        epoch_slots := 1#u32,
        positions := 24#u32,
        chains := 1#u32
      },
    cap := lottery.terms.Rate.ONE_IN_A_THOUSAND
  }

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::PER_SLOT_EIGHT_CHAINS]
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
@[global_simps, irreducible]
def _root_.table_vrf.lottery.terms.Terms.PER_SLOT_EIGHT_CHAINS : lottery.terms.Terms :=
  {
    shape :=
      {
        window_slots := 4096#u32,
        epoch_slots := 1#u32,
        positions := 16#u32,
        chains := 8#u32
      },
    cap := lottery.terms.Rate.ONE_IN_A_THOUSAND
  }

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::new]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.new
  (shape : lottery.terms.Shape) (cap : lottery.terms.Rate) :
  Result (core.result.Result lottery.terms.Terms error.Error)
  := do
  let i ← types.SLOTS
  let b ← core.num.U32.is_multiple_of i shape.window_slots
  if b
  then
    let b1 ← core.num.U32.is_multiple_of shape.window_slots shape.epoch_slots
    if b1
    then
      let i1 ← types.SLOTS
      let i2 ← i1 / shape.window_slots
      let b2 ← core.num.U32.is_multiple_of i2 shape.chains
      if b2
      then
        if shape.positions = 0#u32
        then ok (core.result.Result.Err lottery.terms.BAD_POSITIONS)
        else
          if shape.positions > shape.window_slots
          then ok (core.result.Result.Err lottery.terms.BAD_POSITIONS)
          else
            if cap.numerator = 0#u32
            then ok (core.result.Result.Err lottery.terms.BAD_CAP)
            else
              if cap.numerator >= cap.denominator
              then ok (core.result.Result.Err lottery.terms.BAD_CAP)
              else ok (core.result.Result.Ok { shape, cap })
      else ok (core.result.Result.Err lottery.terms.BAD_CHAINS)
    else ok (core.result.Result.Err lottery.terms.BAD_EPOCH)
  else ok (core.result.Result.Err lottery.terms.BAD_WINDOW)

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::tree_height]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.tree_height
  (self : lottery.terms.Terms) : Result Std.Usize := do
  let i ← core.num.U32.trailing_zeros self.shape.chains
  ok (UScalar.cast .Usize i)

/-- [table_vrf::lottery::terms::{table_vrf::lottery::terms::Terms}::ticket_bytes]:
    Source: 'designs/d-hash/rust/src/lottery/terms.rs' -/
def _root_.table_vrf.lottery.terms.Terms.ticket_bytes
  (self : lottery.terms.Terms) : Result Std.Usize := do
  let i ← lottery.terms.Terms.tree_height self
  chains.Opening.size i

end table_vrf
