import ThresholdCircuits.LowerBounds.Vote

/-!
# Probabilistic sign rank

If the signs of a random matrix tell the entries `1` from the entries `-1` with a gap `γ`, then a vote among `O(1 / γ²)`
samples is right on nearly all entries.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset Real

variable {n : ℕ} {μ : Law (Matrix (Bits n) (Bits n) ℝ)} {γ p : ℝ}

/-- The signs of the random matrix tell the entries `1` of the Walsh–Hadamard matrix from the entries `-1`. -/
structure SignsHaveGap (μ : Law (Matrix (Bits n) (Bits n) ℝ)) (p γ : ℝ) : Prop where
  pos : 0 < γ
  ones : ∀ x y, walshHadamard ℝ n x y = 1 → p + γ ≤ μ.pr fun P => 0 < P x y
  others : ∀ x y, walshHadamard ℝ n x y = -1 → (μ.pr fun P => 0 < P x y) ≤ p

/-- Both kinds of entry occur, so the gap is at most 1. -/
theorem SignsHaveGap.le_one (gap : SignsHaveGap μ p γ) (hn : 1 ≤ n) : γ ≤ 1 := by
  have h₁ := gap.ones (fun _ => false) (fun _ => false) (by simp [hadamard_eq_prod])
  have h₂ := gap.others (· = ⟨0, hn⟩) (fun _ => true) (by simp [hadamard_eq_prod])
  linarith [h₁.trans (μ.pr_le_one _), (μ.pr_nonneg _).trans h₂]

/-- **Amplification.** Count the positive signs among `m` samples, and compare the count with the middle of the gap. -/
theorem SignsHaveGap.exists_vote (gap : SignsHaveGap μ p γ) {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (enough : 1 ≤ ε * (m * (γ / 2) ^ 2)) :
    ∃ (P : Fin m → Matrix (Bits n) (Bits n) ℝ) (vote : (Fin m → Bool) → Bool), (∀ i, P i ∈ μ.support) ∧
      fraction (fun x y => innerProduct x y ≠ vote fun i => 0 < P i x y) ≤ ε := by
  classical
  obtain ⟨P, mem, few⟩ := exists_samples μ (fun P x y => 0 < P x y) (half_pos gap.pos) hε enough
  refine ⟨P, fun σ => (#{i | σ i} : ℝ) / m ≤ p + γ / 2, mem,
    le_trans (fraction_mono fun x y wrong => le_of_not_gt fun close => wrong ?_) few⟩
  obtain ⟨lower, upper⟩ := abs_lt.1 close
  simp only [decide_eq_true_eq]
  cases value : innerProduct x y
  · exact (decide_eq_false (not_le.2 (by linarith [gap.ones x y (by simp [hadamard_apply, value])]))).symm
  · exact (decide_eq_true (by linarith [gap.others x y (by simp [hadamard_apply, value])])).symm

/-- The statement `ProbabilisticSignRank`, for odd `n` too. -/
theorem sign_rank_bound (h : PolynomialExists) :
    ∃ c > (0 : ℝ), ∀ n ≥ 1, ∀ (R : ℕ) (B γ p : ℝ) (μ : Law (Matrix (Bits n) (Bits n) ℝ)), 1 ≤ R → 2 ≤ B →
      (∀ P ∈ μ.support, P.rank ≤ R ∧ ∀ x y, 1 ≤ |P x y| ∧ |P x y| ≤ 2 ^ B) → SignsHaveGap μ p γ →
      c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ γ⁻¹ ^ 6 * logb 2 (2 / γ) * logb 2 B ^ 2 * logb 2 (2 * R / γ) := by
  have hε := sparsity_pos
  obtain ⟨C, hC, bound⟩ := vote_bound h
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (32 / sparsity) one_lt_two
  refine ⟨(C * ((128 / sparsity) ^ 3 * (a + 2) * 16))⁻¹, by positivity, fun n hn R B γ p μ hR hB always gap => ?_⟩
  have hγ := gap.pos
  have le := gap.le_one hn
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have wide : 2 * (R : ℝ) ≤ 2 * R / γ := le_div_self (by positivity) hγ le
  obtain ⟨m, hm, enough, size⟩ := exists_sample_size (ε := sparsity / 16) (by positivity)
    (by linarith [sparsity_le_one]) (half_pos hγ) (by linarith)
  obtain ⟨P, vote, mem, right⟩ := gap.exists_vote (by positivity) enough
  -- Round the three logarithms up to whole numbers.
  obtain ⟨d, hd, digits, logγ⟩ := exists_digits (le_div_self zero_le_two hγ le)
  obtain ⟨c, hc, digitsB, logB⟩ := exists_digits hB
  obtain ⟨r, hr, digitsR, logR⟩ := exists_digits (le_trans (by linarith) wide)
  have few : m ≤ 2 ^ ((a + 2) * d) := by
    have : (m : ℝ) ≤ 2 ^ a * (2 ^ d) ^ 2 :=
      calc (m : ℝ) ≤ 32 / sparsity * (2 / γ) ^ 2 := size.trans_eq (by field_simp; ring)
        _ ≤ _ := by gcongr
    rw [← pow_mul, ← pow_add] at this
    exact le_trans (by exact_mod_cast this) (Nat.pow_le_pow_right two_pos (by nlinarith only [hd] : a + d * 2 ≤ _))
  have range : (2 : ℝ) ^ B < 2 ^ 2 ^ c := by
    rw [← rpow_natCast]
    exact rpow_lt_rpow_of_exponent_lt one_lt_two (by exact_mod_cast digitsB)
  have voters : Voters (fun i x y => P i x y) ((a + 2) * d) c r :=
    { pos := ⟨hm, Nat.mul_pos (by omega) hd, hc, hr⟩
      few
      rank := ⟨R, (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith),
        fun i => lowRank_iff_rank_le.2 (always _ (mem i)).1⟩
      size := fun i x y => ((always _ (mem i)).2 x y).imp_right (·.trans_lt range) }
  have root := bound n m _ c r _ vote voters right
  have nonneg : 0 ≤ logb 2 (2 / γ) := by linarith [d.cast_nonneg (α := ℝ)]
  rw [inv_mul_le_iff₀ (by positivity)]
  push_cast at root
  calc _ ≤ _ := root
    _ ≤ C * ((2 / (sparsity / 16 * (γ / 2) ^ 2)) ^ 3 * ((a + 2) * (2 * logb 2 (2 / γ))) * (2 * logb 2 B) ^ 2 *
        (2 * logb 2 (2 * R / γ))) := by gcongr
    _ = _ := by field_simp; ring

/-- **The bound on probabilistic sign rank.** -/
theorem probabilisticSignRank (h : PolynomialExists) : ProbabilisticSignRank :=
  let ⟨c, hc, bound⟩ := sign_rank_bound h
  ⟨c, hc, fun n hn _ R B γ p hR hB hγ μ always ones others =>
    bound n (by omega) R B γ p μ hR hB always ⟨hγ, ones, others⟩⟩

end ThresholdCircuits.LowerBounds
