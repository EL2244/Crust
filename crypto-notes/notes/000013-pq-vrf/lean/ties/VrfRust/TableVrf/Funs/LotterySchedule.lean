-- Written by lean/ties/translate.py from the crate table-vrf. Do not edit.
import Aeneas
import Rust.Std.Funs
import VrfRust.TableVrf.Types
import VrfRust.TableVrf.Ext
import VrfRust.TableVrf.Funs.LotteryTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace table_vrf

variable [X : Ext]

/-- [table_vrf::lottery::schedule::{table_vrf::lottery::schedule::Schedule}::position]:
    Source: 'designs/d-hash/rust/src/lottery/schedule.rs' -/
def _root_.table_vrf.lottery.schedule.Schedule.position
  (self : lottery.schedule.Schedule) : Result chains.Position := do
  lottery.terms.Terms.position self.terms self.window self.spent

/-- [table_vrf::lottery::schedule::{table_vrf::lottery::schedule::Schedule}::epoch]:
    Source: 'designs/d-hash/rust/src/lottery/schedule.rs' -/
def _root_.table_vrf.lottery.schedule.Schedule.epoch
  (self : lottery.schedule.Schedule) : Result Std.U32 := do
  lottery.terms.Terms.epoch_of self.terms self.slot

/-- [table_vrf::lottery::schedule::{table_vrf::lottery::schedule::Schedule}::spent]:
    Source: 'designs/d-hash/rust/src/lottery/schedule.rs' -/
def _root_.table_vrf.lottery.schedule.Schedule.impl.spent
  (self : lottery.schedule.Schedule) : Result Std.U32 := do
  ok self.spent

/-- [table_vrf::lottery::schedule::{table_vrf::lottery::schedule::Schedule}::at_window]:
    Source: 'designs/d-hash/rust/src/lottery/schedule.rs' -/
def _root_.table_vrf.lottery.schedule.Schedule.at_window
  (terms : lottery.terms.Terms) (window : Std.U32) :
  Result lottery.schedule.Schedule
  := do
  let s ← lottery.terms.Terms.impl.shape terms
  let i ← window * s.window_slots
  ok { terms, window, slot := i, spent := 0#u32 }

/-- [table_vrf::lottery::schedule::{table_vrf::lottery::schedule::Schedule}::advance]:
    Source: 'designs/d-hash/rust/src/lottery/schedule.rs' -/
def _root_.table_vrf.lottery.schedule.Schedule.advance
  (self : lottery.schedule.Schedule) (gap : Std.U32) :
  Result ((Option types.Slot) × lottery.schedule.Schedule)
  := do
  let shape ← lottery.terms.Terms.impl.shape self.terms
  let i ← lottery.schedule.Schedule.epoch self
  let i1 ← i + 1#u32
  let epoch_end ← i1 * shape.epoch_slots
  let landing ← self.slot + gap
  let (i2, i3, candidate) ←
    if landing < epoch_end
    then
      do
      let i4 ← landing + 1#u32
      let i5 ← self.spent + 1#u32
      ok (i4, i5, some landing)
    else ok (epoch_end, self.spent, none)
  if i3 = shape.positions
  then
    let i4 ← self.window + 1#u32
    let self1 ← lottery.schedule.Schedule.at_window self.terms i4
    ok (candidate, self1)
  else
    let i4 ← lottery.terms.Terms.window_of self.terms i2
    if i4 != self.window
    then
      let i5 ← self.window + 1#u32
      let self1 ← lottery.schedule.Schedule.at_window self.terms i5
      ok (candidate, self1)
    else ok (candidate, { self with slot := i2, spent := i3 })

/-- [table_vrf::lottery::schedule::{table_vrf::lottery::schedule::Schedule}::slot]:
    Source: 'designs/d-hash/rust/src/lottery/schedule.rs' -/
def _root_.table_vrf.lottery.schedule.Schedule.impl.slot
  (self : lottery.schedule.Schedule) : Result Std.U32 := do
  ok self.slot

end table_vrf
