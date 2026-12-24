import LpnToLwe.Generator.FromOneWay
import Shared.LinearAlgebra.GrowthTactic

/-!
# Seeds of polylogarithmic length

A subexponentially hard one-way function on `(log n) ^ O(1)` bits resists circuits of any size polynomial in `n`. Its
generator therefore takes polylogarithmic space and time.
-/

noncomputable section
namespace LpnToLwe
open Filter Real

/-- There are good lengths with hardness `m²` whose space and time are polynomial in `m`. -/
theorem WeakSubexponentialOneWay.goodLengths (h : WeakSubexponentialOneWay) :
    ∃ A : ℕ, ∀ᶠ m : ℕ in atTop, ∃ ℓ, GoodLength ℓ (m ^ 2 : ℕ) (m ^ A : ℕ) (m ^ A : ℕ) := by
  obtain ⟨α, β, hα, good⟩ := h
  obtain ⟨a, ha⟩ := exists_nat_gt (2 / α)
  obtain ⟨b, hb⟩ := exists_nat_ge β
  have pos : 0 < a := Nat.cast_pos.1 ((div_pos two_pos hα).trans ha)
  refine ⟨(a + 1) * b, ?_⟩
  filter_upwards [(tendsto_pow_atTop pos.ne').eventually good, eventually_ge_atTop 2] with m ⟨ℓ, above, below, good⟩ two
  have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (by omega)
  have size : (ℓ : ℝ) ^ β ≤ (m ^ ((a + 1) * b) : ℕ) := by
    refine (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 ((Nat.one_le_pow _ _ (by omega)).trans above)) hb).trans ?_
    rw [rpow_natCast, pow_mul, pow_succ']
    exact_mod_cast Nat.pow_le_pow_left (below.trans (Nat.mul_le_mul_right _ two)) b
  refine ⟨ℓ, good.mono ?_ size size⟩
  calc ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ ((2 : ℕ) : ℝ) := by rw [rpow_natCast, Nat.cast_pow]
    _ ≤ (m : ℝ) ^ (a * α) := rpow_le_rpow_of_exponent_le one (by exact_mod_cast ((div_lt_iff₀ hα).1 ha).le)
    _ ≤ _ := by rw [rpow_mul m.cast_nonneg, rpow_natCast]; gcongr; exact_mod_cast above

/-- One bound `(log n) ^ B` on space and time serves for every polynomial number of outputs and size of attacker. -/
theorem WeakSubexponentialOneWay.generators (h : WeakSubexponentialOneWay) :
    ∃ B ≥ 2, ∀ c : ℕ, 0 < c → ∀ᶠ n : ℕ in atTop,
      HasGenerator (n ^ c) (1 / (n : ℝ) ^ c) (n ^ c) 1 (Nat.log 2 n ^ B) (Nat.log 2 n ^ B) := by
  obtain ⟨A, good⟩ := h.goodLengths
  obtain ⟨C, generator⟩ := generator_of_goodLength
  refine ⟨(A + 1) * (C + 2), by nlinarith, fun c hc => ?_⟩
  have log := Nat.tendsto_log_atTop one_lt_two
  have small : ∀ᶠ n : ℕ in atTop, Nat.log 2 n ^ A + Nat.log 2 n ^ A + 2 ≤ n := by growth
  have hard (e : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ e ≤ 2 ^ Nat.log 2 n ^ 2 := by growth
  filter_upwards [log.eventually good, log.eventually (eventually_ge_atTop (C + 2)), small, hard ((c + 1) * C)]
    with n ⟨ℓ, good⟩ large small hard
  have self := Nat.le_self_pow hc.ne' n
  have total : Nat.log 2 n ^ A + Nat.log 2 n ^ A + n ^ c + 2 ≤ n ^ (c + 1) :=
    le_trans (by omega) (Nat.mul_le_mul_left (n ^ c) (show 2 ≤ n by omega))
  rw [← Nat.cast_pow]
  refine generator ℓ _ _ (n ^ c) 1 _ good ?_ (by omega) _ ?_ _ ?_
  · rw [rpow_natCast]
    exact_mod_cast (Nat.pow_le_pow_left total C).trans (pow_mul n _ _ ▸ hard)
  · calc _ ≤ Nat.log 2 n ^ (A + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  · calc _ ≤ (Nat.log 2 n ^ (A + 1)) ^ C :=
          Nat.pow_le_pow_left (le_trans (by omega) (Nat.mul_le_mul_left (Nat.log 2 n ^ A) (show 2 ≤ _ by omega))) C
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))

end LpnToLwe
