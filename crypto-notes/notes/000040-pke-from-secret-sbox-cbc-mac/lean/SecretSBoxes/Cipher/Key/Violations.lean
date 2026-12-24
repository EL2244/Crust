import SecretSBoxes.Cipher.Key.Equations
import Shared.LinearAlgebra.Means
import Shared.Probability.Fourier.Binary

/-!
# Tables that are far from a solution violate many equations

The equations ask that a sum of lookups in tables of bits `t` depend only on the sum of lookups in the permutations `A`.
One solution is `t j v = ⟨α, A j v⟩ + c j`. If a fraction `δ` of the entries has to be changed to reach such a solution, then
on each fibre of the sum of the `A`, the sum of the `t` takes each of its two values with probability at least `δ`. The proof
is the Fourier analysis of the linearity test, and it needs three tables.
-/

noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Finset

variable {K w : ℕ}

/-- The number of ones in a list of tables of bits. -/
def weight (e : Fin K → Word w → F2) : ℝ := ∑ j, ∑ v, if e j v = 1 then 1 else 0

theorem weight_nonneg (e : Fin K → Word w → F2) : 0 ≤ weight e :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- The correlation of a table of bits with a parity of the output of `A`. -/
def correlation (A : SBox w) (t : Word w → F2) (α : Word w) : ℝ := (unif (Word w)).ex fun v => bitSign (t v + α ⬝ᵥ A v)

theorem sum_correlation_sq (A : SBox w) (t : Word w → F2) : ∑ α, correlation A t α ^ 2 = 1 := by
  have coefficient (α) : correlation A t α = Cube.coeffAt (fun u => bitSign (t (A.symm u))) α :=
    Eq.trans (Law.ex_congr _ fun v => by simp only [bitSign_add, Equiv.symm_apply_apply]) (ex_unif_equiv A _)
  simp only [coefficient, Cube.parseval_coeffAt, bitSign_sq, Law.ex_const]

variable (A : Fin K → SBox w) (t : Fin K → Word w → F2)

/-- The bias of the sum of the `t` on a fibre, by Fourier expansion of the fibre. -/
theorem bias_on_fibre (s : Word w) (b : F2) :
    N w * (((unif (Column K w)).pr fun a => ∑ j, A j (a j) = s) -
      2 * (unif (Column K w)).pr fun a => ∑ j, A j (a j) = s ∧ lookups t a ≠ b) =
    ∑ α, bitSign (b + α ⬝ᵥ s) * ∏ j, correlation (A j) (t j) α := by
  have expand (a : Column K w) (α : Word w) : bitSign (b + α ⬝ᵥ s) * ∏ j, bitSign (t j (a j) + α ⬝ᵥ A j (a j)) =
      bitSign (lookups t a + b) * bitSign ((∑ j, A j (a j) + s) ⬝ᵥ α) := by
    rw [← bitSign_sum, ← bitSign_add, ← bitSign_add, sum_add_distrib, dotProduct_comm _ α, dotProduct_add, dotProduct_sum,
      lookups]
    congr 1
    ring
  simp only [correlation, ← ex_unif_prod, ← Law.ex_const_mul, ← Law.ex_sum, Law.pr_eq, ← Law.ex_sub]
  refine Law.ex_congr _ fun a => ?_
  simp only [expand, ← mul_sum, Cube.sum_bitSign_dotProduct, LinearBits.add_eq_zero]
  simp only [bitSign_zmod, F2.add_eq_one_iff]
  by_cases fibre : ∑ j, A j (a j) = s <;> by_cases agree : lookups t a = b <;> norm_num [fibre, agree]

/-- Of three or more factors, two are summed by Parseval's identity, and the rest are bounded by their mean. -/
theorem sum_prod_correlation_le (hK : 3 ≤ K) {m : ℝ} (mean : ∀ α, (∑ j, |correlation (A j) (t j) α|) / K ≤ m) :
    ∑ α, ∏ j, |correlation (A j) (t j) α| ≤ m := by
  have K_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have term (α) : ∏ j, |correlation (A j) (t j) α| ≤ m * ((∑ j, correlation (A j) (t j) α ^ 2) / K) := by
    have amgm := Real.prod_le_average_pow univ (fun j => |correlation (A j) (t j) α|) fun _ _ => abs_nonneg _
    have squares := sum_div_card_sq_le_sum_sq_div_card (s := univ) (f := fun j => |correlation (A j) (t j) α|)
    simp only [card_univ, Fintype.card_fin, sq_abs] at amgm squares
    have nonneg : 0 ≤ (∑ j, |correlation (A j) (t j) α|) / K := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) K_pos.le
    have le_one : (∑ j, |correlation (A j) (t j) α|) / K ≤ 1 := (div_le_one K_pos).2 <|
      (sum_le_sum fun j _ => Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le).trans (by simp)
    refine (amgm.trans (pow_le_pow_of_le_one nonneg le_one hK)).trans ?_
    rw [pow_succ']
    exact mul_le_mul (mean α) squares (sq_nonneg _) (nonneg.trans (mean α))
  refine (sum_le_sum fun α _ => term α).trans_eq ?_
  rw [← mul_sum, ← sum_div, sum_comm]
  simp [sum_correlation_sq, K_pos.ne']

/-- Take from `t` the nearest solution. What remains violates the equations in proportion to its weight. -/
theorem exists_error (hK : 3 ≤ K) (balanced : ∀ s, ((unif (Column K w)).pr fun a => ∑ j, A j (a j) = s) = 1 / N w) :
    ∃ (e : Fin K → Word w → F2) (g : Word w → F2), (∀ a, lookups e a = lookups t a + g (∑ j, A j (a j))) ∧
      ∀ s b, weight e / (K * N w) ≤ N w * (unif (Column K w)).pr fun a => ∑ j, A j (a j) = s ∧ lookups e a ≠ b := by
  have K_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have N_pos := one_pos.trans_le (one_le_N w)
  obtain ⟨α, -, best⟩ := exists_max_image univ (fun α => (∑ j, |correlation (A j) (t j) α|) / K) univ_nonempty
  let c (j : Fin K) : F2 := if 0 ≤ correlation (A j) (t j) α then 0 else 1
  let e (j : Fin K) (v : Word w) : F2 := t j v + α ⬝ᵥ A j v + c j
  have split (a : Column K w) : lookups e a = lookups t a + (α ⬝ᵥ ∑ j, A j (a j) + ∑ j, c j) := by
    simp only [lookups, e, sum_add_distrib, dotProduct_sum, add_assoc]
  have each (j) : |correlation (A j) (t j) α| = 1 - 2 * ((∑ v, if e j v = 1 then (1 : ℝ) else 0) / N w) := by
    rw [← card_word, ← ex_unif, ← Law.pr_eq, ← Law.ex_bitSign, Law.ex_congr _ fun v => bitSign_add _ (c j), Law.ex_mul_const,
      ← correlation]
    by_cases sign : 0 ≤ correlation (A j) (t j) α
    · simp [c, sign, abs_of_nonneg sign]
    · simp [c, sign, abs_of_neg (not_le.1 sign)]
  have mean : (∑ j, |correlation (A j) (t j) α|) / K = 1 - 2 * (weight e / (K * N w)) := by
    simp only [each, sum_sub_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, weight]
    field_simp
  refine ⟨e, fun s => α ⬝ᵥ s + ∑ j, c j, split, fun s b => ?_⟩
  have bias := (bias_on_fibre A t s (b - (α ⬝ᵥ s + ∑ j, c j))).trans_le <|
    (sum_le_sum fun β _ => (le_abs_self _).trans_eq (by rw [abs_mul, abs_bitSign, one_mul, abs_prod])).trans
      (sum_prod_correlation_le A t hK fun β => (best β (mem_univ β)).trans_eq mean)
  rw [balanced, mul_sub, mul_one_div_cancel N_pos.ne'] at bias
  rw [Law.pr_congr _ (F := fun a => ∑ j, A j (a j) = s ∧ lookups t a ≠ b - (α ⬝ᵥ s + ∑ j, c j)) fun a =>
    and_congr_right fun fibre => by rw [split, fibre, Ne, Ne, eq_sub_iff_add_eq]]
  linarith

end SecretSBoxes.Cipher
