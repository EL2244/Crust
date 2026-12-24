import Mathlib

/-! Diagonal choice: suppose that for each level `C` and all large `t` there is an object good up to level `C`.
Then there is a single sequence of objects that, at each level, is good for all large `t`. -/

noncomputable section

namespace Pke

open Filter

/-- Diagonal choice: for each `t`, pick an object good up to the greatest attainable level `C ≤ t`. -/
theorem exists_diagonal {α : ℕ → Type*} (Q : ∀ t, α t → Prop) (P : ∀ t, ℕ → α t → Prop)
    (hQ : ∀ t, ∃ a, Q t a)
    (hP : ∀ C, ∀ᶠ t in atTop, ∃ a, Q t a ∧ ∀ C' ≤ C, P t C' a) :
    ∃ f : ∀ t, α t, (∀ t, Q t (f t)) ∧ ∀ C, ∀ᶠ t in atTop, P t C (f t) := by
  classical
  let G : ℕ → ℕ → Prop := fun t C => ∃ a, Q t a ∧ ∀ C' ≤ C, P t C' a
  have key : ∀ t, ∃ a, Q t a ∧ ∀ C ≤ t, G t C → P t C a := by
    intro t
    by_cases h : ∃ C ≤ t, G t C
    · obtain ⟨C, hC, hG⟩ := h
      obtain ⟨a, ha, hPa⟩ : G t (Nat.findGreatest (G t) t) := Nat.findGreatest_spec hC hG
      exact ⟨a, ha, fun C' hC' hG' => hPa C' (Nat.le_findGreatest hC' hG')⟩
    · obtain ⟨a, ha⟩ := hQ t
      exact ⟨a, ha, fun C hC hG => absurd ⟨C, hC, hG⟩ h⟩
  choose f hf hPf using key
  refine ⟨f, hf, fun C => ?_⟩
  filter_upwards [hP C, eventually_ge_atTop C] with t hG ht using hPf t C ht hG

end Pke
