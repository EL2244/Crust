import PayingToy.PaidClosedCase
import MergedToy.MergedClosedCase
import Join.WideKitInstances
import Witness.BlockProofAtSizes
import Witness.BranchKitMet
import Witness.Cheats
import Witness.FreezeInstances
import Witness.KeccakVector
import Witness.KitPartsMet
import Witness.LaidApprovalMet
import Witness.MergeToyAtSizes
import Witness.PruneMutants
import Witness.RuleMutants
import Witness.SeamToy
import Witness.TypedEmpty
/-! What stage1_tied and both_tied count as a loss and as a query, and their work factors, written out again.
The imports bring all instances and broken variants of the two bounds into the build of this folder, where changed definitions are tried. -/
open Classical
namespace LoggedLedger.Witness
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger WitnessLedger.Par
section
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Y : Bare is P) (ops : List (Op P)) (o : Out F P)
/-- The chain that remains after the moves, with what the program names. -/
noncomputable def left : View P := let c := trail Y.δ ops
  ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => Y.port Y.d0.2.2.1.2.1), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
theorem bad_iff : Y.Bad ops o ↔ (Tr (left Y ops o).ch ∧ (left Y ops o).Rng Y.G) ∧
    ((left Y ops o).Sup o.claims ∨ (left Y ops o).Dbl ∨ (left Y ops o).Dev) := .rfl
theorem broken_iff (tr) : Y.Broken tr o ↔ Y.Bad (o.moves.map fun m => m.elim .undo fun b =>
    .apply b.forms b.mints fun xs => decide (Y.Covers tr b xs)) {o with lg := o.lg.filter (·.2.Ok)} := .rfl
/-- A block with no forms to cover needs only that its proofs pass. -/
theorem covers_nil (tr b) : Y.Covers tr b [] ↔ b.more = true ∧ ∀ z ∈ b.shown, Y.V7 tr z.1 := by simp [Bare.Covers]
end
section
variable {W A O : Type} [Fintype A] (c : W → ℕ) (w : W) (o : O) (μ : W → Law A) (k : (W → Option A) → O → ℝ)
theorem ask_costs : (Wp.ask w fun _ => .done o : Wp W A O).Costs c 1 (c w) := ⟨one_pos, le_rfl, fun _ => trivial⟩
theorem ask_not_free (m) : ¬ (Wp.ask w fun _ => .done o : Wp W A O).Costs c 0 m := fun h => absurd h.1 (lt_irrefl 0)
theorem two_asks (m) : ¬ (Wp.ask w fun _ => .ask w fun _ => .done o : Wp W A O).Costs c 1 m ∨ IsEmpty A :=
  (isEmpty_or_nonempty A).elim .inr fun ⟨a⟩ => .inl fun h => absurd (h.2.2 a).1 (lt_irrefl 0)
theorem fields_count (n m) (h : m < c w) : ¬ (Wp.ask w fun _ => .done o : Wp W A O).Costs c n m := fun x => absurd x.2.1 h.not_ge
theorem fields_add (a : A) (n m) (h : m < 2 * c w) : ¬ (Wp.ask w fun _ => .ask w fun _ => .done o : Wp W A O).Costs c n m :=
  fun x => by have := x.2.1; have := (x.2.2 a).2.1; omega
/-- A fresh call is drawn from μ and recorded; a repeated call hears the recorded answer. -/
theorem fresh_call (f : A → O) : (Wp.ask w fun a => .done (f a)).val μ k (fun _ => none) =
    (μ w).E fun a => k (Function.update (fun _ => none) w (some a)) (f a) := rfl
theorem repeated_call (f : A → O) (tr a) (h : tr w = some a) : (Wp.ask w fun a => .done (f a)).val μ k tr = k tr (f a) := by
  simp [Wp.val, h]
end
/-- The rows behind the figures 2^120 and 2^111, and the work factors that they grant. -/
theorem first_row : ∃ r ∈ crows, r.bits = 1202 ∧ r.level = 1 / 2 ∧ r.ch = 1 ∧
    r.W 60 = 0.7071 * 2 ^ 240 ∧ r.W 62 = 0.7071 * 2 ^ 240 :=
  ⟨_, .head _, rfl, rfl, rfl, by norm_num [CRow.W, wf], by norm_num [CRow.W, wf]⟩
theorem second_row : ∃ r ∈ srows, r.bits = 1111 ∧ r.level = 1 / 2 ∧ r.ch = 1 ∧
    r.W 60 = 0.7071 * 2 ^ 240 ∧ r.W 62 = 0.7071 * 2 ^ 240 :=
  ⟨s35_60_1a, .head _, rfl, by norm_num [s35_60_1a], rfl, by norm_num [NRow.W, wf, s35_60_1a], by norm_num [NRow.W, wf, s35_60_1a]⟩
end LoggedLedger.Witness
