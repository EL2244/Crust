import BranchLedger.Rules
/-! Three schedules that meet the rules B1-B6, each at a point where one rule decides. -/
namespace BranchLedgers.Rules
/-- An end that falls exactly at h0 = 3 under the calendar of branch 0 is moved to 9 by branch 1, which starts there: Rules admits it. -/
def moved : Rules where
  br t := if t < 3 then 0 else 1
  cut f := f * 9
  era t := t / 9
  γ _ := 1
  Λ _ := 2
  dT _ := 25
  own b t := if b = 0 then t / 3 else t / 9
  era_cut _ _ := by omega
  own_mono b _ _ h := by by_cases c : b = 0 <;> simp [c] <;> omega
  own_eq t u h := by by_cases c : t < 3 <;> simp [c]; omega
  life _ := by omega
  gap _ := by omega
  deep _ := by omega
theorem moved_end : moved.own (moved.br 2) 3 = 1 ∧ moved.era 3 = 0 ∧ ¬ moved.Seam 2 := by decide
/-- A trace: epochs of 10 up to 30, then one of 100; lag 1 to 25 at h0 = 35. Without the seam rule AT h0, anchor 35 has index 1 in epoch 3. -/
def longLag : Rules where
  br t := if t < 35 then 0 else 1
  cut f := if f ≤ 3 then 10 * f else 100 * f - 270
  era t := if t < 30 then t / 10 else (t + 270) / 100
  γ b := if b = 0 then 1 else 25
  Λ _ := 5
  dT _ := 25
  own _ t := if t < 30 then t / 10 else (t + 270) / 100
  era_cut f t := by split_ifs <;> omega
  own_mono _ a b h := by dsimp only; split_ifs <;> omega
  own_eq _ _ _ := rfl
  life _ := by omega
  gap f := by split_ifs <;> omega
  deep _ := by omega
theorem longLag_refused : longLag.era 35 = 3 ∧ longLag.era (35 - longLag.γ (longLag.br 35)) = 1 ∧ longLag.Seam 34 ∧ longLag.cites 1 35 35 = false := by decide
/-- A trace: h0 = 2^15 + 300, new lag 0, life 100, δ = 100. The new rule alone drops N_0 at L = h0; block h0 - 1 still reads it. -/
theorem seam_keeps : let R := two (2 ^ 15 + 300) 0 100 25 (by decide); let h0 := 2 ^ 15 + 300
    ¬ (h0 + 1 < R.cut 1 + R.γ (R.br h0) + R.Λ (R.br h0) + 100) ∧ h0 < (h0 - 1) + R.Λ (R.br h0) + 100 ∧
    R.era (h0 - 1 - R.γ (R.br (h0 - 1))) = 0 ∧ R.KeepS 100 h0 0 := by
  refine ⟨by decide, by decide, by decide, .inr ⟨2 ^ 15 + 299, by decide, by decide, by decide, by decide⟩⟩
end BranchLedgers.Rules
#print axioms BranchLedgers.Rules.moved_end
#print axioms BranchLedgers.Rules.longLag_refused
#print axioms BranchLedgers.Rules.seam_keeps
