import AdviceCollisions.Reduction
import AdviceCollisions.Statements
import AdviceCollisions.Success
import Shared.LinearAlgebra.GrowthTactic

/-!
# Choosing the number of levels (Corollary 4.3)

Each level moves the exponent closer to its correct value, but brings in more logarithms. With `h = √(lg N / lg lg N)` levels the
two losses are equal, and both are `N ^ o(1)`.
-/

noncomputable section
namespace AdviceCollisions
open Filter
variable {N S T : ℕ}

local notation "lg" => Real.logb 2

theorem four_le_lg (hN : 16 ≤ N) : 4 ≤ lg N := by
  have large : (16 : ℝ) ≤ N := by exact_mod_cast hN
  exact_mod_cast (Real.le_logb_iff_pow_le (b := 2) (x := N) (k := 4) one_lt_two (by linarith)).2 (by linarith)

theorem exists_bound_le (hN : 16 ≤ N) (hT : T ≤ N) :
    ∃ h, 1 ≤ h ∧ 2 * bound N S T h ≤ 2 ^ (163 * √(lg N * lg (lg N))) * ((S * T ^ 2 + T ^ 3) / N) := by
  have n_ge := four_le_lg hN
  have N_eq : 2 ^ lg N = (N : ℝ) := Real.two_rpow_logb (Nat.cast_pos.2 (by omega))
  have min_le : (min S T : ℝ) ≤ 2 ^ lg N := (min_le_right _ _).trans ((Nat.cast_le.2 hT).trans N_eq.ge)
  simp only [bound]
  generalize lg N = n at n_ge min_le
  have n_pos : 0 < n := by linarith
  have l_ge : (2 : ℕ) ≤ lg n := (Real.le_logb_iff_pow_le one_lt_two n_pos).2 (by linarith)
  have l_le := Real.logb_two_le_self n_pos.le
  have n_eq := Real.two_rpow_logb n_pos
  generalize lg n = l at l_ge l_le n_eq
  rw [Nat.cast_ofNat] at l_ge
  have l_pos : 0 < l := by linarith
  have le_r : l ≤ √(n * l) := Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
  have square := Real.mul_self_sqrt (mul_pos n_pos l_pos).le
  generalize √(n * l) = r at le_r square
  have r_pos : 0 < r := by linarith
  have h_pos : 0 < ⌈r / l⌉₊ := Nat.ceil_pos.2 (by positivity)
  have lower := (div_le_iff₀ l_pos).1 (Nat.le_ceil (r / l))
  have upper := (lt_div_iff₀ l_pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos r_pos l_pos).le))
  generalize ⌈r / l⌉₊ = h at h_pos lower upper
  have exponent : (min S T : ℝ) ^ (2 / h : ℝ) ≤ 2 ^ (2 * r) := by
    refine (Real.rpow_le_rpow (by positivity) min_le (by positivity)).trans ?_
    rw [← Real.rpow_mul zero_le_two, Real.rpow_le_rpow_left_iff one_lt_two, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 h_pos)]
    exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left lower r_pos.le]) l_pos
  have logarithms : (2 ^ 14 * n) ^ (2 * h + 16) ≤ 2 ^ (160 * r) := by
    rw [← n_eq, ← Real.rpow_natCast 2 14, ← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      Real.rpow_le_rpow_left_iff one_lt_two]
    push_cast
    linarith [mul_le_mul_of_nonneg_left l_ge (Nat.cast_nonneg h)]
  refine ⟨h, h_pos, ?_⟩
  calc _ ≤ 2 ^ r * (2 ^ (2 * r) * 2 ^ (160 * r) * ((S * T ^ 2 + T ^ 3) / N : ℝ)) := by
        gcongr ?_ * (?_ * ?_ * _)
        exact (Real.rpow_one 2).ge.trans ((Real.rpow_le_rpow_left_iff one_lt_two).2 (by linarith))
    _ = _ := by
        rw [← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, show r + (2 * r + 160 * r) = 163 * r by ring]

/-- **Corollary 4.3.** -/
theorem subpolynomial_loss : SubpolynomialLoss := by
  refine ⟨163, fun N M S T B _ hN hB A => ?_⟩
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rcases T.eq_zero_or_pos with rfl | T_pos
  · rw [Nat.le_zero.1 hB, A.success_zero]
    positivity
  have T_ge : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T_pos
  rcases le_total N T with many | few
  · refine (A.success_le_one B).trans (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity)) ?_)
    exact (one_le_div N_pos).2
      (le_add_of_nonneg_of_le (by positivity) ((Nat.cast_le.2 many).trans (le_self_pow₀ T_ge (by norm_num))))
  -- One more qubit of advice at most doubles the bound, and makes `S` positive.
  obtain ⟨h, h_pos, loss⟩ := exists_bound_le (S := S + 1) hN few
  have main := A.success_le_bound (S := S + 1) (by rwa [ZMod.card]) S.le_succ S.succ_pos T_pos hB h_pos
  have double : ((S + 1 : ℕ) * T ^ 2 + T ^ 3 : ℝ) / N ≤ 2 * ((S * T ^ 2 + T ^ 3) / N) := by
    rw [← mul_div_assoc]
    gcongr ?_ / _
    push_cast
    linarith [mul_le_mul_of_nonneg_left T_ge (sq_nonneg (T : ℝ)), mul_nonneg (Nat.cast_nonneg S) (sq_nonneg (T : ℝ))]
  rw [ZMod.card] at main
  linarith [mul_le_mul_of_nonneg_left double (Real.rpow_nonneg zero_le_two (163 * √(lg N * lg (lg N))))]

/-- **The gains only add.** -/
theorem gains_only_add : GainsOnlyAdd := by
  obtain ⟨c, corollary⟩ := subpolynomial_loss
  intro δ δ_pos
  have slower : ∀ᶠ N : ℕ in atTop, c * √(lg N * lg (lg N)) ≤ lg N * δ := by growth
  filter_upwards [slower, eventually_ge_atTop 16] with N slower hN _ M S T A
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  calc _ ≤ _ := corollary N M S T T hN le_rfl A
    _ ≤ 2 ^ (lg N * δ) * ((S * T ^ 2 + T ^ 3) / N : ℝ) :=
        mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_left_iff one_lt_two).2 slower) (by positivity)
    _ = _ := by
        rw [Real.rpow_mul zero_le_two, Real.two_rpow_logb N_pos, Real.rpow_sub N_pos, Real.rpow_one, div_div_eq_mul_div]
        ring

end AdviceCollisions
