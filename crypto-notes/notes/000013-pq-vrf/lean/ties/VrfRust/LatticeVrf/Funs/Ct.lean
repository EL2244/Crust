-- Written by lean/ties/translate.py from the crate lattice-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.LatticeVrf.Types
import VrfRust.LatticeVrf.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace lattice_vrf

variable [X : Ext]

/-- [lattice_vrf::ct::{lattice_vrf::ct::Choice}::TRUE]
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
@[global_simps, irreducible] def _root_.lattice_vrf.ct.Choice.TRUE : ct.Choice := (-1)#i64

/-- [lattice_vrf::ct::{lattice_vrf::ct::Choice}::negative]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.Choice.negative (x : Std.I64) : Result ct.Choice := do
  let i ← x >>> 63#i32
  let i1 ← core.hint.black_box i
  ok i1

/-- [lattice_vrf::ct::{lattice_vrf::ct::Choice}::odd]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.Choice.odd (x : Std.U64) : Result ct.Choice := do
  let i ← x <<< 63#i32
  let i1 ← lift (UScalar.hcast .I64 i)
  ct.Choice.negative i1

/-- [lattice_vrf::ct::{lattice_vrf::ct::Choice}::select]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.Choice.select
  (self : ct.Choice) (if_true : Std.I64) (if_false : Std.I64) :
  Result Std.I64
  := do
  let i ← lift (if_true ^^^ if_false)
  let i1 ← lift (self &&& i)
  ok (if_false ^^^ i1)

/-- [lattice_vrf::ct::{lattice_vrf::ct::Choice}::select_u128]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.Choice.select_u128
  (self : ct.Choice) (if_true : Std.U128) (if_false : Std.U128) :
  Result Std.U128
  := do
  let i ← lift (IScalar.cast .I128 self)
  let i1 ← lift (IScalar.hcast .U128 i)
  let i2 ← lift (if_true ^^^ if_false)
  let i3 ← lift (i1 &&& i2)
  ok (if_false ^^^ i3)

/-- [lattice_vrf::ct::{lattice_vrf::ct::Choice}::declassify]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.Choice.declassify (self : ct.Choice) : Result Bool := do
  ok (self != 0#i64)

/-- [lattice_vrf::ct::{impl core::ops::bit::Not<lattice_vrf::ct::Choice> for lattice_vrf::ct::Choice}::not]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.Choice.Insts.CoreOpsBitNotChoice.not
  (self : ct.Choice) : Result ct.Choice := do
  let i ← lift (~~~ self)
  ok i

/-- [lattice_vrf::ct::{impl core::ops::bit::BitAnd<lattice_vrf::ct::Choice, lattice_vrf::ct::Choice> for lattice_vrf::ct::Choice}::bitand]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand
  (self : ct.Choice) (other : ct.Choice) : Result ct.Choice := do
  let i ← lift (self &&& other)
  ok i

/-- [lattice_vrf::ct::{impl core::ops::bit::BitOr<lattice_vrf::ct::Choice, lattice_vrf::ct::Choice> for lattice_vrf::ct::Choice}::bitor]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor
  (self : ct.Choice) (other : ct.Choice) : Result ct.Choice := do
  let i ← lift (self ||| other)
  ok i

/-- [lattice_vrf::ct::{lattice_vrf::ct::RangeChecks}::new]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.RangeChecks.new : Result ct.RangeChecks := do
  ok { slack := 0#i32 }

/-- [lattice_vrf::ct::{lattice_vrf::ct::RangeChecks}::within]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.RangeChecks.within
  (self : ct.RangeChecks) (value : Std.I32) (low : Std.I32) (high : Std.I32) :
  Result ct.RangeChecks
  := do
  let i ← value - low
  let i1 ← high - value
  let i2 ← lift (i ||| i1)
  let i3 ← lift (self.slack ||| i2)
  ok { slack := i3 }

/-- [lattice_vrf::ct::{lattice_vrf::ct::RangeChecks}::keeps_from_ends]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.RangeChecks.keeps_from_ends
  (self : ct.RangeChecks) (value : Std.I32) (margin : Std.I32)
  (width : Std.I32) :
  Result ct.RangeChecks
  := do
  let i ← width - margin
  let i1 ← i - 1#i32
  ct.RangeChecks.within self value margin i1

/-- [lattice_vrf::ct::{lattice_vrf::ct::RangeChecks}::passed]:
    Source: 'designs/d-lattice/rust/src/ct.rs' -/
def _root_.lattice_vrf.ct.RangeChecks.passed (self : ct.RangeChecks) : Result ct.Choice := do
  let i ← lift (IScalar.cast .I64 self.slack)
  let c ← ct.Choice.negative i
  ct.Choice.Insts.CoreOpsBitNotChoice.not c

end lattice_vrf
