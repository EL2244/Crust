import Shared.LinearAlgebra.Estimates

/-!
# Monomials that repeat no exponent often (the count in Lemma 11.2)

Consider the monomials in `n` variables in which no positive exponent occurs more than `s` times, and give a monomial of
degree `D` the weight `2⁻ᴰ`. Their total weight is `exp (O(s log² n))`: each of the first `log n` exponents is given to
at most `s` of the variables, and the larger exponents hardly count.
-/

namespace ThreeQueryLCC.AnyField

open Finset Real
open Fintype (card)

variable {ι : Type} [Fintype ι] {s k : ℕ}

/-- No positive exponent occurs more than `s` times in `α`. -/
def FewRepeats (s : ℕ) (α : ι →₀ ℕ) : Prop := ∀ d, #{j | α j = d + 1} ≤ s

/-- The total weight of the sets of size at most `s`. -/
theorem sum_small_sets_le {x : ℝ} (hx : 0 ≤ x) : ∑ T : Finset ι with #T ≤ s, x ^ #T ≤ (1 + card ι * x) ^ s := by
  classical
  rw [add_comm, add_pow, ← sum_fiberwise_of_maps_to' (g := Finset.card) (t := range (s + 1))
    fun T hT => by simpa [Nat.lt_succ_iff] using hT]
  refine sum_le_sum fun j hj => ?_
  have count : #{T ∈ ({T | #T ≤ s} : Finset (Finset ι)) | #T = j} ≤ card ι ^ j * s.choose j := calc
    _ ≤ #(powersetCard j (univ : Finset ι)) := card_le_card fun T hT => by simp [(mem_filter.1 hT).2]
    _ ≤ card ι ^ j := by rw [card_powersetCard]; exact Nat.choose_le_pow _ _
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  rw [sum_const, nsmul_eq_mul, one_pow, mul_one, mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mod_cast count) (by positivity)

/-- The sum of `ln (1 + x / 2ᵈ)` over `d ≥ 1` is `O(ln² x)`. -/
theorem sum_log_halves_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ d ∈ range k, log (1 + x * (1 / 2) ^ (d + 1)) ≤ 4 * (log (1 + x) + log (1 + x) ^ 2) := by
  induction k generalizing x with
  | zero => have := log_nonneg (le_add_of_nonneg_right hx); rw [sum_range_zero]; positivity
  | succ k ih =>
    have halve (d : ℕ) : x * (1 / 2) ^ (d + 1) = x / 2 * (1 / 2) ^ d := by ring
    have rest := ih (x := x / 2) (by positivity)
    rw [sum_range_succ', halve 0, pow_zero, mul_one, sum_congr rfl fun d _ => by rw [halve]]
    have nonneg : 0 ≤ log (1 + x / 2) := log_nonneg (by linarith)
    have small : log (1 + x / 2) ≤ x / 2 := log_one_add_le (by linarith)
    have gain : x / 2 ≤ (log (1 + x) - log (1 + x / 2)) * (1 + x) := by
      have := le_log_sub_log (x := 1 + x / 2) (y := 1 + x) (by positivity) (by positivity)
      linarith [(div_le_iff₀ (by positivity)).1 this]
    have mono : log (1 + x / 2) ≤ log (1 + x) := log_le_log (by positivity) (by linarith)
    rcases le_total x 1 with le | le
    · nlinarith
    · have : 1 / 4 ≤ log (1 + x) - log (1 + x / 2) := by nlinarith
      nlinarith

/-- A monomial is determined by the sets of variables that have the exponents `1, 2, …`, and its weight is a product
over these sets. -/
theorem sum_fewRepeats_le_prod {A : Finset (ι →₀ ℕ)} {x : ℝ} (hx : 0 ≤ x)
    (hA : ∀ α ∈ A, FewRepeats s α ∧ ∀ j, α j ≤ k) :
    ∑ α ∈ A, x ^ ∑ j, α j ≤ ∏ d ∈ range k, (1 + card ι * x ^ (d + 1)) ^ s := by
  classical
  let levels (α : ι →₀ ℕ) (d : Fin k) : Finset ι := {j | α j = d + 1}
  have exponent (α) (hα : α ∈ A) (j) : α j = ∑ d : Fin k, if j ∈ levels α d then d.val + 1 else 0 := by
    have le := (hA α hα).2 j
    simp only [levels, mem_filter, mem_univ, true_and]
    rw [Fin.sum_univ_eq_sum_range fun d => if α j = d + 1 then d + 1 else 0]
    generalize α j = a at le
    cases a <;> simp [Nat.lt_iff_add_one_le, le]
  have injective : Set.InjOn levels A := fun α hα α' hα' eq => by ext j; rw [exponent α hα, exponent α' hα', eq]
  calc ∑ α ∈ A, x ^ ∑ j, α j = ∑ T ∈ A.image levels, ∏ d : Fin k, (x ^ (d + 1 : ℕ)) ^ #(T d) := by
        rw [sum_image injective]
        refine sum_congr rfl fun α hα => ?_
        rw [sum_congr rfl fun j _ => exponent α hα j, sum_comm]
        simp [← pow_mul, prod_pow_eq_pow_sum, mul_comm]
    _ ≤ ∏ d : Fin k, ∑ T : Finset ι with #T ≤ s, (x ^ (d + 1 : ℕ)) ^ #T := by
        rw [prod_univ_sum]
        refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun α hα => ?_) fun _ _ _ => by positivity
        exact Fintype.mem_piFinset.2 fun d => mem_filter.2 ⟨mem_univ _, (hA α hα).1 d⟩
    _ ≤ _ := by
        rw [← Fin.prod_univ_eq_prod_range]
        exact prod_le_prod₀ (fun _ _ => by positivity) fun d _ => sum_small_sets_le (by positivity)

/-- The total weight is `exp (O(s log² n))`. -/
theorem sum_fewRepeats_le {A : Finset (ι →₀ ℕ)} (hA : ∀ α ∈ A, FewRepeats s α ∧ ∀ j, α j ≤ k) :
    ∑ α ∈ A, (1 / 2 : ℝ) ^ ∑ j, α j ≤ exp (s * (4 * (log (1 + card ι) + log (1 + card ι) ^ 2))) := calc
  _ ≤ ∏ d ∈ range k, (1 + card ι * (1 / 2 : ℝ) ^ (d + 1)) ^ s := sum_fewRepeats_le_prod (by norm_num) hA
  _ = exp (s * ∑ d ∈ range k, log (1 + card ι * (1 / 2) ^ (d + 1))) := by
    rw [mul_sum, exp_sum]
    exact prod_congr rfl fun d _ => by rw [exp_nat_mul, exp_log (by positivity)]
  _ ≤ _ := exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_log_halves_le k (Nat.cast_nonneg _)) s.cast_nonneg)

end ThreeQueryLCC.AnyField
