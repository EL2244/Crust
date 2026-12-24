import Vrf.Symmetric.Keys.Statement.Algebra
/-! # Exactness at zero -/
noncomputable section
namespace Vrf.Symmetric.Keys
open MvPolynomial Finset

theorem exactAtZero : ExactAtZero := fun F _ _ hF s => by
  by_cases h : s = 0
  · subst h; exact ⟨fun t => by simp [eq_comm], by simp, 0, by simp⟩
  have p : s ^ 255 = 1 := by simpa [hF] using FiniteField.pow_card_sub_one_eq_one s h
  have one (t : F) (e : s ^ 2 * t = s) : t = s ^ 254 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 h) ?_
    rw [e, ← pow_add, show 2 + 254 = 255 + 1 from rfl, pow_succ, p, one_mul]
  refine ⟨fun t => ⟨fun e => one t e.1, ?_⟩, fun ν => one _, s ^ 238, ?_, ?_⟩
  · rintro rfl
    exact ⟨by linear_combination s * p, by linear_combination s ^ 254 * p⟩
  · rw [← pow_mul, show 238 * 16 = 255 * 14 + 238 from rfl, pow_add, pow_mul, p, one_pow, one_mul]
  · linear_combination s * p
end Vrf.Symmetric.Keys
