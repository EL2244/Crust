import Vrf.Math.Leftover.Proof.General
/-! Characters and invariance. -/
namespace Vrf.Leftover.Proof
open Classical Common Finset
open scoped ENNReal

theorem eq_zero_of_chars {G : Type} [AddCommGroup G] [Fintype G] (h : G → ℂ) (e : ∀ χ : AddChar G ℂ, ∑ g, h g * χ g = 0) (x : G) :
    h x = 0 := by
  have : ∑ χ : AddChar G ℂ, (∑ g, h g * χ g) * χ (-x) = h x * Fintype.card G := by
    simp only [sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, AddChar.sum_apply_eq_ite, add_neg_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  simpa [e] using this.symm

theorem characters : Characters := fun G _ _ K μ => by
  have m (k x : G) : μ.map (· + k) x = μ (x - k) := by
    simpa [sub_eq_add_neg] using Subgaussian.map_equiv_apply μ (Equiv.addRight k) x
  have s (χ : AddChar G ℂ) (k : G) : ∑ g, ((μ (g - k)).toReal : ℂ) * χ g = (∑ g, ((μ g).toReal : ℂ) * χ g) * χ k := by
    rw [← Equiv.sum_comp (Equiv.addRight k), sum_mul]
    simp [AddChar.map_add_eq_mul, mul_assoc]
  refine ⟨⟨fun h k hk => PMF.ext fun x => ?_, fun h χ ⟨k, hk, h1⟩ => ?_⟩, fun h => ?_⟩
  · have := eq_zero_of_chars (fun g => ((μ (g - k)).toReal : ℂ) - (μ g).toReal) (fun χ => by
      simp only [sub_mul, sum_sub_distrib, s]
      by_cases h1 : χ k = 1
      · simp [h1]
      · simp [h χ ⟨k, hk, h1⟩]) x
    rw [m]
    exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top _) (μ.apply_ne_top _)).1 (by exact_mod_cast sub_eq_zero.1 this)
  · have := s χ k
    simp only [← m, h k hk] at this
    by_contra h0
    exact h1 (mul_left_cancel₀ h0 (this.symm.trans (mul_one _).symm))
  · have e (k : K) : μ k = μ 0 := by rw [← h k k.2, m, sub_self, h k k.2]
    rw [Flat, PMF.toOuterMeasure_apply, ← _root_.tsum_subtype]
    refine le_of_eq ?_
    change _ = ∑' k : K, μ k
    simp [e]
end Vrf.Leftover.Proof
