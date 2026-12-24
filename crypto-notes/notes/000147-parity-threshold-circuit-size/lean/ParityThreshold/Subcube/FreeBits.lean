import Shared.Probability.Concentration.WithoutReplacement

/-!
# The free bits (Section 3.3)

A random set of `k` candidates uses up half a margin on average, and by a Chernoff bound it rarely uses up a whole one. The
paper takes one bit from each of `k` parts. We take a uniform `k`-element set, for which the same bound holds.
-/

namespace ParityThreshold

open Finset Real

variable {ι γ : Type} [Fintype γ] {L : ℝ} {k : ℕ}

/-- Suppose that there are fewer than `2 ^ L` gates, that every share `y g i` is at most `1 / (4 L)`, and that `k` average
shares add up to at most a half. Then some `k` bits have shares that add up to less than one, for every gate. -/
theorem exists_free_bits (y : γ → ι → ℝ) (C : Finset ι) (hk : k < #C) (hL : 0 < L) (gates : Fintype.card γ < (2 : ℝ) ^ L)
    (nonneg : ∀ g i, 0 ≤ y g i) (each : ∀ g, ∀ i ∈ C, y g i ≤ 1 / (4 * L)) (total : ∀ g, k * ∑ i ∈ C, y g i ≤ #C / 2) :
    ∃ S : Finset ι, #S = k ∧ ∀ g, ∑ i ∈ S, y g i < 1 := by
  have : Nonempty C := (card_pos.1 (Nat.zero_lt_of_lt hk)).to_subtype
  have sets : (powersetCard k (univ : Finset C)).Nonempty := powersetCard_nonempty.2 (by simpa using hk.le)
  have rare (g) : ((unifOn _ sets).pr fun S => 1 ≤ ∑ i ∈ S, y g i) ≤ (2 ^ L)⁻¹ := by
    have chernoff := subPoisson_subset_sum sets (w := fun i : C => 4 * L * y g i) fun i =>
      ⟨mul_nonneg (by positivity) (nonneg g i), (le_div_iff₀' (by positivity)).1 (each g i i.2)⟩
    have mean : k * ((unif C).ex fun i => 4 * L * y g i) ≤ 2 * L := by
      rw [ex_unif, ← mul_sum, sum_coe_sort C (y g), Fintype.card_coe, ← mul_div_assoc,
        div_le_iff₀ (Nat.cast_pos.2 (Nat.zero_lt_of_lt hk))]
      linarith [mul_le_mul_of_nonneg_left (total g) hL.le]
    calc _ ≤ (unifOn _ sets).pr fun S => 4 * L ≤ ∑ i ∈ S, 4 * L * y g i :=
          Law.pr_mono _ fun S h => by rw [← mul_sum]; exact le_mul_of_one_le_right (by positivity) h
      _ ≤ exp (2 * L * (2 - 1) - log 2 * (4 * L)) := chernoff.upper_of_one_le mean one_le_two _
      _ ≤ (2 ^ L)⁻¹ := by
          rw [rpow_def_of_pos two_pos, ← exp_neg, exp_le_exp]
          have : 2 / 3 ≤ log 2 := by linarith [log_two_gt_d9]
          linarith [mul_le_mul_of_nonneg_right this hL.le]
  obtain ⟨S, hS, good⟩ := Law.exists_not_of_pr_lt_one _ <| (Law.pr_exists_le_card_mul_const _ rare).trans_lt <| by
    rwa [← div_eq_mul_inv, div_lt_one (rpow_pos_of_pos two_pos L)]
  rw [support_unifOn, mem_powersetCard] at hS
  exact ⟨S.map (Function.Embedding.subtype _), (card_map _).trans hS.2,
    fun g => (sum_map _ _ _).trans_lt (not_le.1 fun h => good ⟨g, h⟩)⟩

end ParityThreshold
