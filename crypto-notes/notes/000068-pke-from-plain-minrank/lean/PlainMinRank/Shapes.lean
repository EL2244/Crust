import PlainMinRank.Attackers.Levels
import PlainMinRank.Attackers.Primitives
import Shared.LinearAlgebra.GrowthTactic

/-!
# From all shapes to the region (Lemma 13.7)

Statement (c) of Theorem 7.1 speaks of instances of every shape. It contains the claims about points of Ω, and their version for
rectangular matrices: it is a matter of choosing the margin `e` smaller than the distance to the boundary.
-/

namespace PlainMinRank
open Filter

variable {𝒞 : Circuits} {level : Growth}

/-- The condition on support learning, without its maximum and its quotient. -/
theorem Circuits.AllShapesAreHard.supportLearning {C t S m b K r v : ℕ} {e ε : ℝ} (hard : 𝒞.AllShapesAreHard C e t S ε)
    (pos : 0 < t) (sizes : m ≤ t ^ C ∧ b ≤ t ^ C ∧ K ≤ t ^ C ∧ v ≤ t ^ C) (low : (t : ℝ) ^ e ≤ r) (high : 2 * r ≤ m)
    (words : (t : ℝ) ^ e * m * v ≤ K * r) (above : (t : ℝ) ^ e * m * b ≤ K * r ^ 2) :
    𝒞.LooksUniform (supportLearning m b K r v) S ε := by
  have hr : (0 : ℝ) < r := (Real.rpow_pos_of_pos (Nat.cast_pos.2 pos) e).trans_le low
  refine hard.support m b K r v sizes.1 sizes.2.1 sizes.2.2.1 sizes.2.2.2 low high ?_
  rw [mul_max_of_nonneg _ _ (by positivity), max_le_iff, ← mul_div_assoc, div_le_iff₀ hr]
  exact ⟨words, by linarith⟩

/-- Statement (c) implies statement (b). -/
theorem supportLearning_of_all_shapes (hard : ∀ C e, 0 < e → level.holds (𝒞.AllShapesAreHard C e)) (x y z : ℝ)
    (point : InRegion x y) (nonneg : 0 ≤ z) (few : z < x + y - 1) : Hard 𝒞 level (supportLearningAt x y z) := by
  obtain ⟨hx, hy, lt, above⟩ := point
  obtain ⟨e, he, margin⟩ := exists_between (lt_min hy (lt_min (sub_pos.2 few) (sub_pos.2 above)))
  obtain ⟨margin₁, margin₂, margin₃⟩ : e < y ∧ e < x + y - 1 - z ∧ e < x + 2 * y - 2 := by simpa only [lt_min_iff] using margin
  obtain ⟨C, hC⟩ := exists_nat_gt (x + 1)
  clear margin
  have sizes : ∀ᶠ n : ℕ in atTop, (n ≤ n ^ C ∧ n ≤ n ^ C ∧ power n x ≤ n ^ C ∧ power n z ≤ n ^ C) ∧
      (n : ℝ) ^ e ≤ power n y ∧ 2 * power n y ≤ n ∧ (n : ℝ) ^ e * n * power n z ≤ power n x * power n y ∧
      (n : ℝ) ^ e * n * n ≤ power n x * power n y ^ 2 := by
    unfold power
    growth
  refine Growth.holds_of_eventually ?_
  filter_upwards [Growth.eventually_of_holds (hard C e he) (𝒞.monotonic_allShapesAreHard C e),
    (Lossy.tendsto level.budgets).eventually sizes, Lossy.large (f := level.budgets) 1]
    with _ hard ⟨sizes, low, high, words, above⟩ pos
  exact hard.supportLearning pos sizes low high words above

/-- Statement (c) implies statement (i) of Theorem 14.2. -/
theorem rectangles_of_all_shapes (hard : ∀ C e, 0 < e → level.holds (𝒞.AllShapesAreHard C e)) :
    RectangularRegionIsHard 𝒞 level := by
  refine fun C e he => Growth.holds_of_eventually ?_
  filter_upwards [Lossy.enlarge (3 * C + 1) (Growth.eventually_of_holds (hard C e he) (𝒞.monotonic_allShapesAreHard C e)),
    Lossy.large (f := level.budgets) 9, Lossy.pos (f := level.budgets)]
    with ⟨n, S, ε⟩ hard large pos m b K r hm hb hK low high above
  dsimp only at *
  have one : 1 ≤ n ^ C := Nat.pow_pos (by omega)
  have hr : (0 : ℝ) < r := (Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) e).trans_le low
  -- One noisy codeword is allowed, since there are more columns than the rank.
  have words : (n : ℝ) ^ e * m * (1 : ℕ) ≤ K * r := le_of_mul_le_mul_right (a := (r : ℝ)) (by
    have : (n : ℝ) ^ e * m * r ≤ (n : ℝ) ^ e * m * b := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) (by positivity)
    push_cast
    linarith) hr
  refine (hard.supportLearning (by omega) ⟨hm, hb, hK, one⟩ low (by omega) words above).one_codeword one_pos ?_
  have length : (K + 1) * (m * b) ≤ (n ^ C + n ^ C) * (n ^ C * n ^ C) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hm hb)
  rw [pow_succ, pow_mul']
  generalize n ^ C = T at one length
  linarith [Nat.mul_le_mul_right (T ^ 3 * S) large, Nat.le_mul_of_pos_left S (Nat.pow_pos (n := 3) one),
    Nat.le_mul_of_pos_right (T ^ 3) pos.1]

end PlainMinRank
