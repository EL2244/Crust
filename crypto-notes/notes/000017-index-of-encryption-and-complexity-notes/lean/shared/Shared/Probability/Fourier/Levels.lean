import Shared.Probability.Fourier.Hypercontractivity

/-! # The level-`k` inequality, and the theorem of Kahn, Kalai and Linial -/

noncomputable section

open Finset

namespace Cube

variable {ι : Type*} [Fintype ι] {B : Type} [BitType B] [Finite B] [Nonempty B] {f : (ι → B) → ℝ} {α : ℝ} {k : ℕ}

/-- The level-`k` inequality: a bounded function of small mean has little weight on the sets of size at most `k`. -/
theorem level_k_inequality (bound : ∀ x, |f x| ≤ 1) (mean : ((unif (ι → B)).ex fun x => |f x|) ≤ α) (pos : 0 < α)
    (k1 : 1 ≤ k) (hk : k ≤ 2 * Real.log (1 / α)) {F : Finset (Finset ι)} (hF : ∀ S ∈ F, S.card ≤ k) :
    ∑ S ∈ F, coeff f S ^ 2 ≤ (2 * Real.exp 1 * Real.log (1 / α) / k) ^ k * α ^ 2 := by
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 k1
  have hL : Real.log α = -Real.log (1 / α) := by rw [one_div, Real.log_inv, neg_neg]
  generalize Real.log (1 / α) = L at hk hL ⊢
  have L0 : 0 < 2 * L := k0.trans_le hk
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * (2 * L) = k :=
    ⟨_, div_pos k0 L0, (div_le_one L0).2 hk, div_mul_cancel₀ _ L0.ne'⟩
  refine le_of_mul_le_mul_left ?_ (pow_pos ρ0 k)
  calc ρ ^ k * ∑ S ∈ F, coeff f S ^ 2 ≤ ∑ S ∈ F, ρ ^ S.card * coeff f S ^ 2 := by
        rw [mul_sum]
        exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ρ0.le ρ1 (hF S hS)) (sq_nonneg _)
    _ ≤ ∑ S : Finset ι, ρ ^ S.card * coeff f S ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => by positivity
    _ ≤ α ^ (2 / (1 + ρ)) := small_set_expansion ρ0.le ρ1 bound mean
    _ ≤ Real.exp k * α ^ 2 := by
        rw [← Real.rpow_two, Real.rpow_def_of_pos pos, Real.rpow_def_of_pos pos, ← Real.exp_add, Real.exp_le_exp, hL]
        have : 2 * (1 - ρ) ≤ 2 / (1 + ρ) := (le_div_iff₀ (by linarith)).2 (by linarith [sq_nonneg ρ])
        linarith [mul_le_mul_of_nonneg_left this L0.le]
    _ = _ := by
        rw [← mul_assoc, ← mul_pow, show ρ * (2 * Real.exp 1 * L / k) = Real.exp 1 * (ρ * (2 * L) / k) by ring, hρ,
          div_self k0.ne', mul_one, ← Real.exp_nat_mul, mul_one]
theorem levelWeight_le (bound : ∀ x, |f x| ≤ 1) (mean : ((unif (ι → B)).ex fun x => |f x|) ≤ α) (pos : 0 < α)
    (k1 : 1 ≤ k) (hk : k ≤ 2 * Real.log (1 / α)) :
    levelWeight f k ≤ (2 * Real.exp 1 * Real.log (1 / α) / k) ^ k * α ^ 2 :=
  level_k_inequality bound mean pos k1 hk fun _ hS => (mem_powersetCard.1 hS).2.le

variable [DecidableEq ι]

/-- If a Boolean function has no influence above `δ`, its total influence is at least `Var(f) ln(1/δ) / 6`. -/
theorem variance_mul_log_le_sum_influence (boolean : ∀ x, f x = 1 ∨ f x = -1) {δ : ℝ} (pos : 0 < δ)
    (small : ∀ i, influence f i ≤ δ) : (unif (ι → B)).variance f * Real.log (1 / δ) ≤ 6 * ∑ i, influence f i := by
  have root := Real.sqrt_pos.2 pos
  have one (i : ι) : ∑ S : Finset ι with i ∈ S, (1 / 3) ^ S.card * coeff f S ^ 2 ≤ √δ * influence f i := by
    have values (x y : ι → B) : |(f x - f y) / 2| ≤ 1 ∧ |(f x - f y) / 2| ≤ ((f x - f y) / 2) ^ 2 := by
      rcases boolean x with h | h <;> rcases boolean y with h' | h' <;> norm_num [h, h']
    have main := small_set_expansion (ρ := 1 / 3) (α := influence f i) (f := fun x => (f x - f (flipAt i x)) / 2)
      (by norm_num) (by norm_num) (fun _ => (values _ _).1) (Law.ex_mono _ fun _ => (values _ _).2)
    rw [show (2 / (1 + 1 / 3) : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' (influence_nonneg f i) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.rpow_one] at main
    refine le_trans (le_of_eq ?_) (main.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (small i)) (influence_nonneg f i)))
    rw [sum_filter]
    exact sum_congr rfl fun S _ => by rw [coeff_half_sub_flipAt]; split_ifs <;> simp
  have low := sum_le_sum fun i (_ : i ∈ univ) => one i
  rw [sum_sum_filter_mem, ← mul_sum, ← div_le_iff₀' root] at low
  have each (S : Finset ι) (hS : S ∈ univ.erase ∅) : coeff f S ^ 2 * Real.log (1 / δ) ≤
      2 * (S.card * ((1 / 3) ^ S.card * coeff f S ^ 2) / √δ) + 4 * (S.card * coeff f S ^ 2) := by
    have s1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.2 (card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hS)))
    have u0 : 0 < (1 / 3 : ℝ) ^ S.card / √δ := div_pos (by positivity) root
    have tangent := Real.log_le_sub_one_of_pos u0
    rw [Real.log_div (by positivity) root.ne', Real.log_pow, Real.log_sqrt pos.le] at tangent
    have three : -2 ≤ Real.log (1 / 3) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have key : Real.log (1 / δ) ≤ 2 * (S.card * ((1 / 3) ^ S.card / √δ)) + 4 * S.card := by
      rw [one_div δ, Real.log_inv]
      linarith [le_mul_of_one_le_left u0.le s1, mul_le_mul_of_nonneg_left three (zero_le_one.trans s1)]
    exact (mul_le_mul_of_nonneg_left key (sq_nonneg _)).trans_eq (by ring)
  have total := (sum_le_sum each).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
  rw [← sum_mul, ← variance_eq, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_influence] at total
  linarith

/-- The theorem of Kahn, Kalai and Linial: some coordinate has influence at least `Var(f) ln(n) / 7n`. -/
theorem kkl [Nonempty ι] (boolean : ∀ x, f x = 1 ∨ f x = -1) :
    ∃ i, (unif (ι → B)).variance f * Real.log (Fintype.card ι) ≤ 7 * Fintype.card ι * influence f i := by
  obtain ⟨i, max⟩ := Finite.exists_max (influence f)
  have n0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have total : ∑ j, influence f j ≤ Fintype.card ι * influence f i :=
    (sum_le_sum fun j _ => max j).trans_eq (by simp)
  have v0 := (unif (ι → B)).variance_nonneg f
  refine ⟨i, ?_⟩
  rcases (influence_nonneg f i).eq_or_lt with zero | pos
  · rw [← zero, mul_zero] at total ⊢
    rw [le_antisymm ((variance_le_sum_influence f).trans total) v0, zero_mul]
  have v1 : (unif (ι → B)).variance f ≤ 1 := Law.ex_sub_ex_sq_le _ fun x => by rcases boolean x with h | h <;> simp [h]
  have main := variance_mul_log_le_sum_influence boolean pos max
  have tangent := Real.log_le_sub_one_of_pos (mul_pos n0 pos)
  rw [one_div, Real.log_inv] at main
  rw [Real.log_mul n0.ne' pos.ne'] at tangent
  linarith [mul_le_mul_of_nonneg_left tangent v0, mul_le_of_le_one_left (mul_pos n0 pos).le v1]

end Cube
