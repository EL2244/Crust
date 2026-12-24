import HypercubeSlicing.Slicing
import HypercubeSlicing.Constructions
import Shared.LinearAlgebra.GrowthTactic

/-! # The slicing number, between Theorem 1.1(b) and the constructions -/

namespace HypercubeSlicing

open Real Filter

/-- The least number is attained. -/
theorem exists_slicesEveryEdge (n : ℕ) : ∃ ℓ : Fin (slicingNumber n) → Hyperplane (Fin n), SlicesEveryEdge ℓ :=
  Nat.sInf_mem (s := {m | ∃ ℓ : Fin m → Hyperplane (Fin n), SlicesEveryEdge ℓ}) ⟨n, halving, halving_slicesEveryEdge⟩

theorem SlicesEveryEdge.slicingNumber_le {n m : ℕ} {ℓ : Fin m → Hyperplane (Fin n)} (h : SlicesEveryEdge ℓ) :
    slicingNumber n ≤ m := Nat.sInf_le ⟨ℓ, h⟩

theorem le_slicingNumber {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) / (49 * ⌈logb 2 n⌉₊) ≤ slicingNumber n :=
  have ⟨ℓ, every⟩ := exists_slicesEveryEdge n
  many_hyperplanes_needed n _ ℓ hn every

theorem slicingNumber_le_self (n : ℕ) : slicingNumber n ≤ n := halving_slicesEveryEdge.slicingNumber_le

theorem slicingNumber_add_le (a b : ℕ) : slicingNumber (a + b) ≤ slicingNumber a + slicingNumber b :=
  have ⟨_, first⟩ := exists_slicesEveryEdge a
  have ⟨_, second⟩ := exists_slicesEveryEdge b
  have ⟨_, both⟩ := first.add second
  both.slicingNumber_le

/-- Use Paterson's five hyperplanes on each block of six coordinates. -/
theorem six_mul_slicingNumber_lt (n : ℕ) : 6 * slicingNumber n < 5 * n + 6 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain small | large := lt_or_ge n 6
    · linarith [slicingNumber_le_self n]
    · obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le large
      linarith [slicingNumber_add_le 6 rest, paterson_slicesEveryEdge.slicingNumber_le, ih rest (by omega)]

theorem slicing_number_bounds : SlicingNumberBounds := by
  refine fun n hn => ⟨le_slicingNumber hn, Nat.le_of_lt_add_one ?_⟩
  have blocks : 6 * (slicingNumber n : ℝ) < 5 * n + 6 := mod_cast six_mul_slicingNumber_lt n
  have : (slicingNumber n : ℝ) < ⌈(5 * n / 6 : ℝ)⌉₊ + 1 := by linarith [Nat.le_ceil (5 * n / 6 : ℝ)]
  exact_mod_cast this

/-- **The exponent is 1.** The slicing number is at most `n`, and eventually exceeds `n ^ a` for every `a < 1`. -/
theorem exponent_is_one : ExponentIsOne := by
  have exceeds {a : ℝ} (ha : a < 1) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a < slicingNumber n := by
    have : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a < n / (49 * ⌈logb 2 n⌉₊) := by growth
    filter_upwards [this, eventually_ge_atTop 3] with n small hn using small.trans_le (le_slicingNumber hn)
  refine tendsto_order.2 ⟨fun a below => ?_, fun a above => ?_⟩
  · filter_upwards [exceeds below, eventually_gt_atTop 1] with n large hn
    rwa [lt_logb_iff_rpow_lt (mod_cast hn) (large.trans_le' (by positivity))]
  · filter_upwards [exceeds zero_lt_one, eventually_gt_atTop 1] with n large hn
    rw [logb_lt_iff_lt_rpow (mod_cast hn) (large.trans_le' (by positivity))]
    exact (Nat.cast_le.2 (slicingNumber_le_self n)).trans_lt (self_lt_rpow_of_one_lt (mod_cast hn) above)

end HypercubeSlicing
