import Shared.Probability.Basic

/-! # Likely events that rarely meet are few -/

namespace OneWayActions

variable {α ι : Type}

/-- If events of probability at least `θ` pairwise intersect with probability at most `θ² / 2`, then there are at most
`2 / θ` of them. This takes the place of **the Bonferroni bound** of Section 6.1. The constants differ, because the proof is
by the second moment of the number of events that occur. -/
theorem card_le_of_rarely_meet (μ : Law α) (s : Finset ι) (E : ι → α → Prop) {θ : ℝ} (pos : 0 < θ)
    (likely : ∀ i ∈ s, θ ≤ μ.pr (E i))
    (rare : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (μ.pr fun a => E i a ∧ E j a) ≤ θ ^ 2 / 2) : s.card ≤ 2 / θ := by
  classical
  set m := ∑ i ∈ s, μ.pr (E i) with hm
  have first : s.card * θ ≤ m := by simpa using Finset.sum_le_sum likely
  have second : m ^ 2 ≤ m + (s.card * θ) ^ 2 / 2 :=
    calc m ^ 2 = (μ.ex fun a => ∑ i ∈ s, if E i a then (1 : ℝ) else 0) ^ 2 := by
          simp only [hm, Law.ex_sum, Law.pr_eq]
      _ ≤ μ.ex fun a => (∑ i ∈ s, if E i a then (1 : ℝ) else 0) ^ 2 := μ.ex_sq_le _
      _ = ∑ i ∈ s, ∑ j ∈ s, μ.pr fun a => E i a ∧ E j a := by
          simp only [sq, Finset.sum_mul_sum, Law.ex_sum, Law.pr_eq]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => μ.ex_congr fun a => ?_
          by_cases hi : E i a <;> simp [hi]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i = j then μ.pr (E i) else 0) + θ ^ 2 / 2) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          split_ifs with same
          · exact (μ.pr_mono fun _ h => h.1).trans (le_add_of_nonneg_right (by positivity))
          · simpa using rare i hi j hj same
      _ = m + (s.card * θ) ^ 2 / 2 := by
          simp +contextual only [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_true, Finset.sum_const, nsmul_eq_mul, hm]
          ring
  have nonneg : 0 ≤ s.card * θ := mul_nonneg (Nat.cast_nonneg _) pos.le
  rw [le_div_iff₀ pos]
  generalize s.card * θ = x at first second nonneg
  clear_value m
  clear hm likely rare
  nlinarith

/-- A set is finite if its finite subsets have bounded size. -/
theorem finite_of_card_le {S : Set ι} (n : ℕ) (h : ∀ s : Finset ι, (∀ i ∈ s, i ∈ S) → s.card ≤ n) : S.Finite := by
  by_contra infinite
  obtain ⟨s, sub, card⟩ := Set.Infinite.exists_subset_card_eq infinite (n + 1)
  have := h s fun i hi => sub hi
  omega

end OneWayActions
