import PolynomialFactoring.Mixing.Spectrum

/-!
# Eigenvectors with a large eigenvalue

This is the form of Proposition 11.4 that the inverse theorem uses. If a quadratic phase has an invariant polar form and
correlates with an invariant function, it is such an eigenvector, and is therefore invariant (Lemma 14.4).
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

open scoped ComplexOrder

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype C] [Coding Ω A] [Coding Ω B] [Coding Ω C] {M : Coloring Ω}
  [M.Short 200 A] [M.Short 200 B] [M.Short 200 C]

/-- An eigenvector of the invariant matrix `∑ t, f t (f t)*` is an invariant function if its eigenvalue is a large part
of the trace. -/
theorem invariant_of_eigenvector (deep : 2 * rounds Ω ≤ M.depth) {b : B} {f : C → A → ℂ}
    (hf : M.Invariant b fun p : C × A => f p.1 p.2) {v : A → ℂ} {μ : ℝ}
    (eigen : ∀ x, ∑ t, (∑ y, starRingEnd ℂ (f t y) * v y) * f t x = μ * v x)
    (pos : 0 < μ) (large : ∑ t, ∑ x, ‖f t x‖ ^ 2 ≤ size Ω ^ (1 / 4 : ℝ) * μ) : M.Invariant b v := by
  obtain ⟨G, positive, entry⟩ : ∃ G : Matrix A A ℂ, G.PosSemidef ∧ ∀ x y, G x y = ∑ t, f t x * starRingEnd ℂ (f t y) :=
    ⟨_, Matrix.posSemidef_self_mul_conjTranspose (Matrix.of fun x t => f t x), fun _ _ => rfl⟩
  refine invariant_of_large_eigenvalue (μ := μ) deep (by simp only [entry]; invariant) positive (funext fun x => ?_) ?_
  · change ∑ y, G x y * v y = μ • v x
    rw [Complex.real_smul, ← eigen]
    simp only [entry, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · have trace : RCLike.re G.trace = ∑ t, ∑ x, ‖f t x‖ ^ 2 := by
      change RCLike.re (∑ x, G x x) = _
      simp only [entry, RCLike.mul_conj, ← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re]
      exact sum_comm
    rw [show (1 / 4 : ℝ) = (15 : ℕ) / 60 by norm_num, ← grain_pow] at large
    rw [trace]
    linarith only [large, mul_pos (pow_pos M.grain_pos 15) pos,
      mul_le_mul_of_nonneg_right (M.mul_grain_pow_le 15 20) pos.le]

end PolynomialFactoring.Coloring
