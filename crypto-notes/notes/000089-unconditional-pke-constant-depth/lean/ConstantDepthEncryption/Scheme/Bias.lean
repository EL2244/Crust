import Shared.Algebra.Polynomial.Lagrange
import Shared.Probability.Basic

/-!
# Two laws of a bias with the same first moments (Lemma 6.1, first part)

The divided difference on `δ + 2` points annihilates the polynomials of degree `δ`. So its positive and negative parts, once
normalized, are two laws with the same first `δ` moments. We take the points `0, α, 1, 4, …, δ²`. The first two are so close
together that their coefficients dwarf all the others, and they have opposite signs. So one law is nearly always 0, and the other
is never 0.
-/

noncomputable section

namespace ConstantDepthEncryption

open Finset Polynomial
open scoped Nat

variable {δ : ℕ} {α θ : ℝ}

namespace Bias

/-- The set `Θ = {0, α, 1, 4, …, δ²}`. -/
def points (δ : ℕ) (α : ℝ) : Finset ℝ := insert α ((range (δ + 1)).image fun j : ℕ => (j : ℝ) ^ 2)

/-- The coefficient of `θ` in the divided difference on `Θ`. We negate the points, to make the coefficient of 0 positive. -/
def weight (δ : ℕ) (α θ : ℝ) : ℝ := Lagrange.nodalWeight (points δ α) Neg.neg θ

/-- The positive part of the coefficients for `σ = 0`, and their negative part for `σ = 1`. -/
def part (δ : ℕ) (α : ℝ) (σ : Bool) (θ : ℝ) : ℝ := bif σ then (weight δ α θ)⁻ else (weight δ α θ)⁺

/-- The mass of a part. -/
def total (δ : ℕ) (α : ℝ) (σ : Bool) : ℝ := ∑ θ ∈ points δ α, part δ α σ θ

theorem weight_eq : weight δ α θ = (∏ θ' ∈ (points δ α).erase θ, (θ' - θ))⁻¹ := by
  simp only [weight, Lagrange.nodalWeight, neg_sub_neg, prod_inv_distrib]

theorem part_nonneg (σ : Bool) : 0 ≤ part δ α σ θ := by cases σ <;> simp [part, posPart_nonneg, negPart_nonneg]

end Bias

open Bias

/-- The law `ψ^σ` of Lemma 6.1. (The first case does not arise for the parameters of the lemma.) -/
def bias (δ : ℕ) (α : ℝ) (σ : Bool) : Law ℝ :=
  if h : total δ α σ = 0 then .pure 0
  else .ofFinset (points δ α) (fun θ => part δ α σ θ / total δ α σ)
    (fun _ _ => div_nonneg (part_nonneg σ) (sum_nonneg fun _ _ => part_nonneg σ)) (by rw [← sum_div]; exact div_self h)

/-! ## The distances from one square to the others -/

private theorem prod_smaller_squares {j : ℕ} (k r : ℕ) (sum : k + r = j) :
    (∏ i ∈ range k, |(i : ℝ) ^ 2 - j ^ 2|) * r ! * (j + k) = j * (j + k)! := by
  induction k generalizing r with
  | zero => simp [← sum, mul_comm]
  | succ k ih =>
    have last : |(k : ℝ) ^ 2 - j ^ 2| = (r + 1) * (j + k) := by
      rw [abs_sub_comm, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r + 1) * (j + k)), ← sum]
      exact congrArg _ (by push_cast; ring)
    have ih := ih (r + 1) (by omega)
    rw [prod_range_succ, last, ← add_assoc]
    push_cast [Nat.factorial_succ] at ih ⊢
    linear_combination (j + k + 1) * ih

private theorem prod_other_squares {j : ℕ} (pos : 0 < j) (k : ℕ) :
    2 * ∏ i ∈ (range (j + k + 1)).erase j, |(i : ℝ) ^ 2 - j ^ 2| = k ! * (j + j + k)! := by
  induction k with
  | zero =>
    rw [add_zero, range_add_one, erase_insert notMem_range_self]
    refine mul_left_cancel₀ (by positivity : (j : ℝ) ≠ 0) ?_
    have := prod_smaller_squares j 0 (add_zero j)
    simp only [Nat.factorial_zero, Nat.cast_one, add_zero] at this ⊢
    linear_combination this
  | succ k ih =>
    have last : |((j + k + 1 : ℕ) : ℝ) ^ 2 - j ^ 2| = (k + 1) * (j + j + k + 1) := by
      rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 1) * (j + j + k + 1))]
      exact congrArg _ (by push_cast; ring)
    rw [← add_assoc, range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), last, ← add_assoc]
    push_cast [Nat.factorial_succ]
    linear_combination (k + 1) * (j + j + k + 1) * ih

private theorem factorial_sq_le (j k : ℕ) : (j + k)! ^ 2 ≤ k ! * (j + j + k)! := by
  have step (n : ℕ) : (j + n)! = n ! * (n + 1).ascFactorial j := by rw [Nat.factorial_mul_ascFactorial, add_comm]
  calc (j + k)! ^ 2 = k ! * ((j + k)! * (k + 1).ascFactorial j) := by rw [step k]; ring
    _ ≤ k ! * ((j + k)! * (j + k + 1).ascFactorial j) := by gcongr _ * (_ * ?_); exact Nat.ascFactorial_le j (by omega)
    _ = k ! * (j + j + k)! := by rw [add_assoc j j, step (j + k)]

/-! ## The coefficients -/

private theorem sq_injective : Function.Injective fun j : ℕ => (j : ℝ) ^ 2 := fun i j (eq : (i : ℝ) ^ 2 = j ^ 2) =>
  Nat.pow_left_injective two_ne_zero (by exact_mod_cast eq)

private theorem one_le_sq {j : ℕ} (pos : 0 < j) : (1 : ℝ) ≤ j ^ 2 := one_le_pow₀ (by exact_mod_cast pos)

private theorem zero_mem_points : 0 ∈ points δ α := mem_insert_of_mem (mem_image.2 ⟨0, by simp⟩)

variable (hα : α ∈ Set.Ioc 0 (1 / 2))
include hα

private theorem not_square : α ∉ (range (δ + 1)).image fun j : ℕ => (j : ℝ) ^ 2 := fun mem => by
  obtain ⟨j, -, rfl⟩ := mem_image.1 mem
  rcases j.eq_zero_or_pos with rfl | pos
  · simpa using hα.1
  · linarith [one_le_sq pos, hα.2]

private theorem card_points : #(points δ α) = δ + 2 := by
  rw [points, card_insert_of_notMem (not_square hα), card_image_of_injective _ sq_injective, card_range]

/-- The divided difference of `f` is its coefficient of degree `δ + 1`. If that is zero, the two parts give `f` the same sum. -/
private theorem sum_part_mul_eval {f : ℝ[X]} (degree : f.natDegree ≤ δ) (σ : Bool) :
    ∑ θ ∈ points δ α, part δ α σ θ * f.eval θ = ∑ θ ∈ points δ α, part δ α false θ * f.eval θ := by
  have degree : (f.comp (-X)).natDegree ≤ δ := by simpa [natDegree_comp] using degree
  have top := Lagrange.coeff_eq_sum (s := points δ α) (P := f.comp (-X)) neg_injective.injOn
    (mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt (by rw [card_points hα]; omega)))
  rw [card_points hα, coeff_eq_zero_of_natDegree_lt (by omega)] at top
  have annihilates : ∑ θ ∈ points δ α, weight δ α θ * f.eval θ = 0 := by
    simpa [weight, Lagrange.nodalWeight, div_eq_inv_mul] using top.symm
  have negative (θ : ℝ) : part δ α true θ = part δ α false θ - weight δ α θ :=
    eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 (posPart_sub_negPart _)).symm
  cases σ
  · rfl
  · simp only [negative, sub_mul, sum_sub_distrib, annihilates, sub_zero]

private theorem weight_sq {j : ℕ} (le : j ≤ δ) :
    weight δ α (j ^ 2) = ((α - j ^ 2) * ∏ i ∈ (range (δ + 1)).erase j, ((i : ℝ) ^ 2 - j ^ 2))⁻¹ := by
  have ne : α ≠ j ^ 2 := fun eq => not_square (δ := δ) hα (mem_image.2 ⟨j, mem_range.2 (by omega), eq.symm⟩)
  rw [weight_eq, points, erase_insert_of_ne ne, prod_insert fun mem => not_square hα (mem_of_mem_erase mem),
    ← image_erase sq_injective, prod_image sq_injective.injOn]

private theorem weight_zero : weight δ α 0 = (α * δ ! ^ 2)⁻¹ := by
  have squares : ∏ i ∈ (range (δ + 1)).erase 0, (i : ℝ) ^ 2 = δ ! ^ 2 := by
    rw [range_eq_Ico, ← Nat.Ico_succ_left_eq_erase_Ico, prod_pow, ← Nat.cast_prod, prod_Ico_id_eq_factorial]
  simpa [squares] using weight_sq hα δ.zero_le

private theorem weight_zero_pos : 0 < weight δ α 0 := by
  have := hα.1
  rw [weight_zero hα]
  positivity

private theorem weight_α_nonpos : weight δ α α ≤ 0 := by
  rw [weight_eq, points, erase_insert (not_square hα), prod_image sq_injective.injOn, prod_range_succ', inv_nonpos]
  exact mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun i _ => by linarith [one_le_sq i.add_one_pos, hα.2]) (by simp [hα.1.le])

/-- The coefficient of `j²` is at most `4 α / j²` times that of 0. -/
private theorem abs_weight_sq_le {j : ℕ} (pos : 0 < j) (le : j ≤ δ) :
    |weight δ α (j ^ 2)| ≤ 4 * α * weight δ α 0 * ((j : ℝ) ^ 2)⁻¹ := by
  have far : (j : ℝ) ^ 2 / 2 ≤ |α - j ^ 2| := by linarith [neg_le_abs (α - j ^ 2), one_le_sq pos, hα.2]
  have others : (δ ! : ℝ) ^ 2 / 2 ≤ ∏ i ∈ (range (δ + 1)).erase j, |(i : ℝ) ^ 2 - j ^ 2| := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [div_le_iff₀' two_pos, prod_other_squares pos]
    exact_mod_cast factorial_sq_le j k
  have := hα.1
  rw [weight_sq hα le, weight_zero hα, abs_inv, abs_mul, abs_prod]
  calc _ ≤ ((j : ℝ) ^ 2 / 2 * (δ ! ^ 2 / 2))⁻¹ := by gcongr
    _ = _ := by field_simp; norm_num

/-- The coefficient of 0 makes up nearly all of the positive part, because `∑ 4 / j² = 2 π² / 3 ≤ 7`. -/
private theorem total_le : total δ α false ≤ (1 + 7 * α) * weight δ α 0 := by
  have pos := weight_zero_pos (δ := δ) hα
  have series : ∑ j ∈ (range (δ + 1)).erase 0, ((j : ℝ) ^ 2)⁻¹ ≤ 7 / 4 :=
    calc _ ≤ Real.pi ^ 2 / 6 := by simpa only [one_div] using sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two
      _ ≤ 7 / 4 := by nlinarith only [Real.pi_pos, Real.pi_lt_d2]
  have rest : ∑ j ∈ (range (δ + 1)).erase 0, part δ α false (j ^ 2) ≤ 4 * α * weight δ α 0 * (7 / 4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left series (by have := hα.1; positivity))
    rw [mul_sum]
    refine sum_le_sum fun j mem => (max_le (le_abs_self _) (abs_nonneg _)).trans ?_
    rw [mem_erase, mem_range] at mem
    exact abs_weight_sq_le hα (by omega) (by omega)
  have at_α : part δ α false α = 0 := posPart_eq_zero.2 (weight_α_nonpos hα)
  have at_zero : part δ α false ((0 : ℕ) ^ 2) = weight δ α 0 := by simp [part, pos.le]
  rw [total, points, sum_insert (not_square hα), sum_image sq_injective.injOn, ← add_sum_erase _ _ (mem_range.2 δ.add_one_pos),
    at_α, at_zero]
  linarith

private theorem total_pos : 0 < total δ α false :=
  have : 0 < part δ α false 0 := lt_max_of_lt_left (weight_zero_pos hα)
  this.trans_le (single_le_sum (f := part δ α false) (fun _ _ => part_nonneg false) zero_mem_points)

/-! ## The two laws -/

private theorem ex_bias (σ : Bool) (f : ℝ → ℝ) :
    (bias δ α σ).ex f = (∑ θ ∈ points δ α, part δ α σ θ * f θ) / total δ α false := by
  have same : total δ α σ = total δ α false := by simpa [total] using sum_part_mul_eval (δ := δ) hα (f := 1) (by simp) σ
  rw [bias, dite_eq_right (same ▸ (total_pos hα).ne'), Law.ex_ofFinset, sum_div]
  simp only [same, div_mul_eq_mul_div]

private theorem mass_bias (σ : Bool) : (bias δ α σ).mass θ = (if θ ∈ points δ α then part δ α σ θ else 0) / total δ α false := by
  rw [Law.mass_def, Law.pr_eq, ex_bias hα]
  simp

/-- Both laws live on `Θ`. -/
theorem support_bias (σ : Bool) : (bias δ α σ).support ⊆ points δ α := fun θ mem => by
  by_contra outside
  simp [Law.mem_support, mass_bias hα, outside] at mem

theorem card_support_bias (σ : Bool) : #(bias δ α σ).support ≤ δ + 2 := card_points (δ := δ) hα ▸ card_le_card (support_bias hα σ)

theorem zero_or_mem_of_mem_bias (pos : 0 < δ) {σ : Bool} (mem : θ ∈ (bias δ α σ).support) : θ = 0 ∨ α ≤ θ ∧ θ ≤ δ ^ 2 := by
  rcases mem_insert.1 (support_bias hα σ mem) with rfl | square
  · exact .inr ⟨le_rfl, by linarith [one_le_sq pos, hα.2]⟩
  obtain ⟨j, le, rfl⟩ := mem_image.1 square
  rcases j.eq_zero_or_pos with rfl | pos
  · simp
  · exact .inr ⟨by linarith [one_le_sq pos, hα.2], by gcongr; exact Nat.le_of_lt_succ (mem_range.1 le)⟩

/-- **Lemma 6.1.** The two laws have equal moments up to order `δ`. -/
theorem bias_moments {f : ℝ[X]} (degree : f.natDegree ≤ δ) (σ σ' : Bool) :
    (bias δ α σ).ex (f.eval ·) = (bias δ α σ').ex (f.eval ·) := by
  rw [ex_bias hα, ex_bias hα, sum_part_mul_eval hα degree σ, sum_part_mul_eval hα degree σ']

/-- **Lemma 6.1.** The bias for a 0 is nearly always zero. -/
theorem le_mass_bias_false : 1 - 7 * α ≤ (bias δ α false).mass 0 := by
  have pos := total_pos (δ := δ) hα
  have : 1 ≤ (1 + 7 * α) * (bias δ α false).mass 0 := by
    rw [mass_bias hα, ite_eq_left zero_mem_points, ← mul_div_assoc, one_le_div pos, part, Bool.cond_false,
      posPart_eq_self.2 (weight_zero_pos hα).le]
    exact total_le hα
  linarith [mul_le_mul_of_nonneg_left ((bias δ α false).mass_le_one 0) hα.1.le]

/-- **Lemma 6.1.** The bias for a 1 is never zero. -/
theorem mass_bias_true : (bias δ α true).mass 0 = 0 := by simp [mass_bias hα, part, (weight_zero_pos (δ := δ) hα).le]

end ConstantDepthEncryption
