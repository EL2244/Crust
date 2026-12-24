import ShamirLeakage.Background.RandomPoly

/-! # The Cauchy–Schwarz inequality along the multiples of a polynomial -/

namespace ShamirLeakage

open Polynomial ComplexConjugate

variable {F : Type} [Field F] [Fintype F] {q w : F[X]} {s k : ℕ}

theorem mean_add_multiple (hw : w ∈ (randomMultiple q s).support) (φ : F[X] → ℂ) :
    𝔼 h ∼ randomMultiple q s, φ (h + w) = 𝔼 h ∼ randomMultiple q s, φ h := by
  obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 hw
  simp only [randomMultiple, cex_map, ← mul_add]
  exact mean_shift (mem_support_randomPoly.1 hg) fun f => φ (q * f)

/-- A bounded factor `b` that does not notice multiples of `q` can be removed, at the price of squaring the average and
of differentiating the other factor in the direction of a random multiple. -/
theorem sq_le_mean_differences (low : q.natDegree + s ≤ k) {b : F[X] → ℂ} (bounded : ∀ f, ‖b f‖ ≤ 1)
    (invariant : ∀ f ∈ degreeLT F k, ∀ w ∈ (randomMultiple q s).support, b (f + w) = b f) (Φ : F[X] → ℂ) :
    ‖𝔼 f ∼ randomPoly F k, b f * Φ f‖ ^ 2 ≤
      ‖𝔼 h ∼ randomMultiple q s, 𝔼 f ∼ randomPoly F k, Φ (f + h) * conj (Φ f)‖ := by
  have low (w) (hw : w ∈ (randomMultiple q s).support) := mem_degreeLT_of_mem_randomMultiple hw low
  have shifted : 𝔼 f ∼ randomPoly F k, b f * Φ f = 𝔼 f ∼ randomPoly F k, b f * 𝔼 h ∼ randomMultiple q s, Φ (f + h) := by
    rw [mean_random_shift low]
    refine mean_congr fun f hf => (mean_congr fun w hw => ?_).trans (cex_const_mul _ _ _)
    rw [invariant f (mem_support_randomPoly.1 hf) w hw]
  have square : (((randomPoly F k).ex fun f => ‖𝔼 h ∼ randomMultiple q s, Φ (f + h)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h ∼ randomMultiple q s, 𝔼 f ∼ randomPoly F k, Φ (f + h) * conj (Φ f) := by
    rw [cex_comm, mean_random_shift low]
    simp only [← cex_ofReal, sq_norm_mean]
    refine mean_congr fun f _ => mean_congr fun w hw => (mean_add_multiple hw _).symm.trans ?_
    simp only [add_assoc, add_comm w]
  rw [shifted, ← square]
  exact (sq_norm_mean_mul_le _ bounded _).trans ((Complex.ofReal_re _).symm.trans_le (Complex.re_le_norm _))

end ShamirLeakage
