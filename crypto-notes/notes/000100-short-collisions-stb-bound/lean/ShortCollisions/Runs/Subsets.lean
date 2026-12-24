import ShortCollisions.Runs.Counting
import Shared.Probability.Concentration.Binomial

/-! # Random subsets -/

noncomputable section
namespace ShortCollisions

variable {ι : Type} [Fintype ι] {θ : ℝ}

theorem ex_sum_mem (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (f : ι → ℝ) : ((randomSubset ι θ).ex fun J => ∑ i ∈ J, f i) = θ * ∑ i, f i := by
  classical
  have (J : Finset ι) : ∑ i ∈ J, f i = ∑ i, ind (i ∈ J) * f i := by simp [ind_eq_ite]
  rw [Law.ex_congr _ this]
  simp only [Law.ex_sum, Law.ex_mul_const, ex_ind, pr_randomSubset_mem h0 h1, Finset.mul_sum]

theorem ex_card (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ((randomSubset ι θ).ex fun J => J.card) = θ * Fintype.card ι := by
  simpa using ex_sum_mem h0 h1 fun _ : ι => 1

/-- A sparse random set that contains `i` is unlikely to contain any of a few rivals. -/
theorem pr_isolates (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (i : ι) {rival : ι → Prop} (few : θ * count rival ≤ 1 / 2) :
    θ / 2 ≤ (randomSubset ι θ).pr fun J => i ∈ J ∧ ∀ j ∈ J, rival j → j = i := by
  classical
  have split := (randomSubset ι θ).pr_le_add (E := (i ∈ ·)) (F := fun J => i ∈ J ∧ ∀ j ∈ J, rival j → j = i)
    (G := fun J => ∃ j, (rival j ∧ j ≠ i) ∧ {j, i} ⊆ J) fun J hi => by
      by_cases h : ∃ j ∈ J, rival j ∧ j ≠ i
      · obtain ⟨j, hj, h⟩ := h
        exact .inr ⟨j, h, by simp [Finset.insert_subset_iff, hi, hj]⟩
      · exact .inl ⟨hi, fun j hj r => not_not.1 fun ne => h ⟨j, hj, r, ne⟩⟩
  have clash : ((randomSubset ι θ).pr fun J => ∃ j, (rival j ∧ j ≠ i) ∧ {j, i} ⊆ J) ≤ count rival * θ ^ 2 := by
    rw [count, Finset.sum_mul]
    refine (Law.pr_exists_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases h : rival j ∧ j ≠ i
    · rw [ind_of h.1, one_mul, ← Finset.card_pair h.2, ← pr_randomSubset_superset h0 h1]
      exact Law.pr_mono _ fun _ h => h.2
    · rw [Law.pr_eq_zero _ fun _ h' => h h'.1]
      exact mul_nonneg (ind_nonneg _) (sq_nonneg θ)
  rw [pr_randomSubset_mem h0 h1] at split
  nlinarith [mul_le_mul_of_nonneg_left few h0]

end ShortCollisions
