import OneKey.Game.PartialPerm

/-!
# Coincidences in a random permutation
-/

namespace OneKey
open Equiv Finset

variable {K X : Type} [Fintype K] [Fintype X] [DecidableEq X]

/-- A uniform permutation rarely contains many of `N` given pairs, if each input occurs in at most `μ` of them. -/
theorem pr_many_coincidences (hK : Fintype.card K ≤ Fintype.card X) {μ : ℕ} (hμ : 1 ≤ μ) (n : ℕ) (u v : K → X)
    (hu : ∀ x, #{k | u k = x} ≤ μ) :
    ((unif (Perm X)).pr fun π => μ * n ≤ #{k | π (u k) = v k}) ≤ 1 / n.factorial := by
  let pair (k : K) := (u k, v k)
  have distinct (π : Perm X) (many : μ * n ≤ #{k | π (u k) = v k}) :
      ∃ G ∈ powersetCard n (univ.image pair), Contains π G := by
    have := card_le_mul_card_image (f := pair) {k | π (u k) = v k} μ fun e _ =>
      le_trans (card_le_card fun k hk => mem_filter.2 ⟨mem_univ k, congrArg Prod.fst (mem_filter.1 hk).2⟩) (hu e.1)
    obtain ⟨G, sub, size⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left (many.trans this) hμ)
    exact ⟨G, mem_powersetCard.2 ⟨sub.trans (image_subset_image (subset_univ _)), size⟩,
      Contains.mono (forall_mem_image.2 fun k hk => (mem_filter.1 hk).2) sub⟩
  have each : ∀ G ∈ powersetCard n (univ.image pair),
      (unif (Perm X)).pr (Contains · G) ≤ 1 / (Fintype.card X).descFactorial n := fun G hG => by
    by_cases possible : IsPartialPerm G
    · rw [pr_contains possible, (mem_powersetCard.1 hG).2]
    · rw [Law.pr_eq_zero _ fun π c => possible (Contains.isPartialPerm c)]
      positivity
  calc _ ≤ _ := (Law.pr_mono _ distinct).trans (Law.pr_exists_mem_le_card_mul _ _ each)
    _ ≤ ((Fintype.card X).choose n : ℝ) * (1 / (Fintype.card X).descFactorial n) := by
      rw [card_powersetCard]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose n (card_image_le.trans hK))) (by positivity)
    _ = ((Fintype.card X).choose n / (Fintype.card X).choose n : ℝ) / n.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_one_div, div_div, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_right (div_self_le_one _) (Nat.cast_nonneg _)

end OneKey
