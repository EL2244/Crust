import Shared.Cryptography.Levels
import Shared.LinearAlgebra.Growth

/-! # Reductions whose size and loss are polynomial in the length and in the attacker's size -/

noncomputable section
namespace Cryptography
open Filter Shared Finset

/-- To get security at size `S`, the reduction needs security at `size n S` with advantage `1 / loss n S`. That these are
polynomials is usually proved automatically. -/
theorem Reduces.of_size_and_loss {P Q : ℕ → ℕ → ℝ → Prop} (hP : Monotonic P) (size loss : ℕ → ℕ → ℕ)
    (h : ∀ᶠ n in atTop, ∀ S > 0, ∀ ε > 0, loss n S * ε ≤ (1 : ℝ) → P n (size n S) ε → Q n S (1 / S))
    (poly : ∀ n S : ℕ → ℕ, PolyBounded n → PolyBounded S → PolyBounded fun i => size (n i) (S i) + loss (n i) (S i) := by
      intro n S hn hS; fun_prop) : Reduces P Q := by
  choose worst mem le using fun i => exists_max_image (range (i + 1) ×ˢ range (i + 1))
    (fun p => size p.1 p.2 + loss p.1 p.2) ⟨(0, 0), by simp⟩
  simp only [mem_product, mem_range, Nat.lt_succ_iff] at mem le
  obtain ⟨c, hc⟩ := (poly _ _ (PolyBounded.id.mono fun i => (mem i).1) (PolyBounded.id.mono fun i => (mem i).2)).exists_le_pow
  refine ⟨c, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n h two S T hS hT secure
  have bound : size n S + loss n S ≤ T :=
    (le (max S n) (n, S) ⟨le_max_right .., le_max_left ..⟩).trans ((hc _ (le_max_of_le_right two)).trans hT)
  have pos : (0 : ℝ) < T := Nat.cast_pos.2 ((Nat.pow_pos (lt_max_of_lt_left hS)).trans_le hT)
  refine h S hS (1 / T) (by positivity) ?_ (hP secure (by omega) le_rfl)
  rw [mul_one_div, div_le_one pos]
  exact Nat.cast_le.2 (by omega)

theorem exp_neg_le_one_div_two_pow {x : ℝ} {k : ℕ} (h : k ≤ x) : Real.exp (-x) ≤ 1 / 2 ^ k := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by rwa [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]

end Cryptography
