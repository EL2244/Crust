import ShannonKEM.Background.RangeSums
/-! This file expresses the mean of a function of a bounded random natural number in terms of its
distribution (`avg_pt`), and gives the number of vectors of weight `t` as a rational number. -/
noncomputable section
namespace ShannonKEM.Counting
open Classical
variable {Ξ κ α β : Type} {n t : ℕ}
/-- The mean of `f X`, as a sum over the possible values of `X`. -/
theorem avg_pt (X : α → ℕ) (h : ∀ a, X a ≤ n) (f : ℕ → ℚ) : (avg fun a => f (X a)) = ∑ w ∈ Finset.range (n + 1), f w * Pr fun a => X a = w := by
  rw [avg_congr (g := fun a => ∑ w ∈ Finset.range (n + 1), f w * ind (X a = w)) fun a => by rw [sum_range_mul_ind, ite_eq_left (Nat.lt_succ_of_le (h a))], avg_sum]
  exact sum_range_congr _ fun w _ => avg_mul _ _
theorem card_ch [Fintype κ] : (Nat.card (OfWeight κ t) : ℚ) = Nat.choose (Nat.card κ) t := by rw [card_ofWeight]
end ShannonKEM.Counting
