import CliqueToHypergraph.Reduction.CliqueToTable
import CliqueToHypergraph.Tensor.Reduction

/-!
# From planted clique to tensor PCA

A constant bias on a block with `P` sides of length `√n` has strength of order `n ^ (P / 4)`, so the two thresholds
match.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- **Theorem 5.1**, for any sizes in the range of the reduction. -/
theorem findable_of_pcaSolvable (P : ℕ) : ∃ K : ℕ, ∀ (α strength p : ℝ) (n N κ W Z : ℕ), Sizes K α n N κ →
    0 ≤ strength → strength ≤ fading K α * (n : ℝ) ^ (P / 4 : ℝ) → n ≤ Z → W ≤ Z → PcaSolvable P n strength W p →
      Findable N κ withClique (Z ^ K) (p - 0.05) := by
  obtain ⟨m, K₁, to_table⟩ := tableSolvable_of_pcaSolvable P
  obtain ⟨K₂, to_clique⟩ := findable_of_tableSolvable (P + m)
  obtain ⟨c, wide, hc₁, hc₂⟩ : ∃ c, 10000 ≤ c ∧ K₁ ≤ c ∧ 2 * m + P + 1 ≤ c := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  obtain ⟨K₃, hK₃, exponent⟩ : ∃ K₃, (408 * c) ^ 4 ≤ K₃ ∧ (K₁ + 1) * K₂ ≤ K₃ := ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨K₂ + K₃, fun α strength p n N κ W Z S nonneg weak hn hW solvable => ?_⟩
  have pos := S.pos
  have S₃ := S.mono (Nat.le_add_left K₃ K₂)
  obtain ⟨h, M, fades⟩ := exists_margins wide hK₃ pos S₃.small S₃.large
  have large := M.le_n
  have root := M.one_le_root
  have root' := root.trans M.root_le
  have half : 2 * α ≤ 1 := M.mul_le 2 (M.le_mul_stages (by omega))
  -- The hidden set of the table has about `α √n` vertices.
  obtain ⟨s, low, high⟩ : ∃ s : ℕ, α ^ 2 * √n ≤ s ∧ s ≤ α * √n := by
    have one : 1 ≤ α ^ 2 * √(√n) := by simpa using M.le_root' 1 2 (by omega) (by omega)
    refine ⟨⌊α * √n⌋₊, ?_, Nat.floor_le (by positivity)⟩
    linarith [Nat.lt_floor_add_one (α * √n), mul_le_mul_of_nonneg_left M.root_le (sq_nonneg α),
      mul_le_mul_of_nonneg_right half (show 0 ≤ α * √n by positivity)]
  have rich : K₁ * √(√n) ≤ s :=
    le_trans (mul_le_mul_of_nonneg_right (M.le_root' K₁ 2 hc₁ (by omega)) (by linarith)) <| by
      rwa [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have strong : fading (K₂ + K₃) α * (n : ℝ) ^ (P / 4 : ℝ) ≤ fading K₂ α * (s / √n) ^ m * √s ^ P / 2 := by
    have h₀ := fading_pos K₂ α
    have h₁ : 2 * (α ^ h) ^ c ≤ α ^ (2 * m + P) := (M.mul_pow_le 2 _ (M.le_mul_stages (by omega)) hc₂).trans
      (pow_le_pow_left₀ (by positivity) M.pow_le _)
    have h₂ : α ^ 2 ≤ s / √n := (le_div_iff₀ (by linarith)).2 low
    have h₃ : α * √(√n) ≤ √s := Real.le_sqrt_of_sq_le (by rwa [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)])
    have h₄ : (n : ℝ) ^ (P / 4 : ℝ) = √(√n) ^ P := by
      rw [show (P / 4 : ℝ) = P / 2 / 2 by ring, Real.rpow_div_two_eq_sqrt _ n.cast_nonneg,
        Real.rpow_div_two_eq_sqrt _ (Real.sqrt_nonneg _), Real.rpow_natCast]
    calc _ ≤ fading K₂ α * (α ^ (2 * m + P) / 2) * √(√n) ^ P := by
          rw [fading_add, h₄]; gcongr _ * ?_ * _; linarith
      _ = fading K₂ α * (α ^ 2) ^ m * (α * √(√n)) ^ P / 2 := by ring
      _ ≤ _ := by gcongr _ * ?_ ^ m * ?_ ^ P / 2
  obtain ⟨θ, faint, table⟩ := to_table n s W Z strength (fading K₂ α) p (by omega) hn hW rich
    (high.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) M.le_one))
    ((fading_anti K₂.zero_le α).trans (by simp [fading])) nonneg (weak.trans strong) solvable
  refine (to_clique α θ _ n N κ s (Z ^ (K₁ + 1)) (S.mono (Nat.le_add_right _ _)) high faint
    (hn.trans (Nat.le_self_pow (by omega) Z)) (table.mono (Nat.pow_le_pow_right (by omega) (by omega)))).mono ?_
    (by linarith)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end CliqueToHypergraph
