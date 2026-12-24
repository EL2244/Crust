import Bisection.Background.FiniteSums

/-! # Stochastic domination on a finite set

The weights need not add up to 1, so that some mass may go missing. -/

open Finset

namespace Bisection

variable {α : Type}

/-- The weights `p` give no more than `q` to any function that is non-negative and non-decreasing for `r`. -/
structure Dominated (r : α → α → Prop) (s : Finset α) (p q : α → ℝ) : Prop where
  left_nonneg : ∀ a, 0 ≤ p a
  right_nonneg : ∀ a, 0 ≤ q a
  le : ∀ g : α → ℝ, (∀ a, 0 ≤ g a) → (∀ a b, r a b → g a ≤ g b) → ∑ a ∈ s, p a * g a ≤ ∑ a ∈ s, q a * g a

/-- On an interval of integers it is enough to compare the tails. -/
theorem Dominated.of_tails {low high : ℤ} {p q : ℤ → ℝ} (p₀ : ∀ a, 0 ≤ p a) (q₀ : ∀ a, 0 ≤ q a)
    (tails : ∀ m ∈ Icc low high, ∑ a ∈ Icc m high, p a ≤ ∑ a ∈ Icc m high, q a) :
    Dominated (· ≤ ·) (Icc low high) p q := by
  refine ⟨p₀, q₀, fun g g₀ mono => ?_⟩
  have surplus (m : ℤ) (hm : low ≤ m) : 0 ≤ ∑ a ∈ Icc m high, (q a - p a) := by
    by_cases inside : m ≤ high
    · rw [sum_sub_distrib]
      exact sub_nonneg.2 (tails m (mem_Icc.2 ⟨hm, inside⟩))
    · simp [Icc_eq_empty inside]
  -- Summation by parts, from the top down.
  have parts (n : ℕ) (m : ℤ) (hm : low ≤ m) (near : high < m + n) :
      (∑ a ∈ Icc m high, (q a - p a)) * g m ≤ ∑ a ∈ Icc m high, (q a - p a) * g a := by
    induction n generalizing m with
    | zero => simp [Icc_eq_empty (show ¬m ≤ high by omega)]
    | succ n ih =>
      by_cases inside : m ≤ high
      · rw [sum_Icc_first _ inside, sum_Icc_first _ inside, add_mul]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (mono m (m + 1) (by omega)) (surplus _ (by omega))).trans
          (ih _ (by omega) (by omega)))
      · simp [Icc_eq_empty inside]
  have all := (mul_nonneg (surplus low le_rfl) (g₀ low)).trans (parts (high + 1 - low).toNat low le_rfl (by omega))
  simpa only [sub_mul, sum_sub_distrib, sub_nonneg] using all

/-- Domination applies to two independent arguments, one after the other. -/
theorem Dominated.le₂ {r : α → α → Prop} {s : Finset α} {p q p' q' : α → ℝ} (h : Dominated r s p q)
    (h' : Dominated r s p' q') (g : α → α → ℝ) (g₀ : ∀ a b, 0 ≤ g a b) (left : ∀ a a' b, r a a' → g a b ≤ g a' b)
    (right : ∀ a b b', r b b' → g a b ≤ g a b') :
    ∑ a ∈ s, ∑ b ∈ s, p a * p' b * g a b ≤ ∑ a ∈ s, ∑ b ∈ s, q a * q' b * g a b := by
  simp only [mul_assoc, ← mul_sum]
  refine (h.le _ (fun a => sum_nonneg fun b _ => mul_nonneg (h'.left_nonneg b) (g₀ a b))
    fun a a' le => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (left a a' b le) (h'.left_nonneg b)).trans ?_
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h'.le _ (g₀ a) (right a)) (h.right_nonneg a)

end Bisection
