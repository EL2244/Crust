import Shared.Algebra.MvPolynomial.SchwartzZippel

/-!
# Polynomials on a grid

Interpolation on a grid (the low-degree extension), and the formula for a coefficient of top degree that lies behind Alon's
Combinatorial Nullstellensatz.
-/

noncomputable section

open Finset
open Fintype (piFinset mem_piFinset)

namespace MvPolynomial

variable {σ F : Type*} [Fintype σ] [Field F]

section Interpolation
variable [DecidableEq σ] [DecidableEq F] (S : σ → Finset F) (f : (σ → F) → F)

/-- The polynomial of degree below `|S i|` in each variable `i` that agrees with `f` on the grid `∏ S i`. -/
def lowDegreeExtension : MvPolynomial σ F :=
  ∑ a ∈ piFinset S, C (f a) * ∏ i, ∏ b ∈ (S i).erase (a i), C (a i - b)⁻¹ * (X i - C b)

theorem eval_lowDegreeExtension (x : σ → F) : eval x (lowDegreeExtension S f) =
    ∑ a ∈ piFinset S, f a * ∏ i, ∏ b ∈ (S i).erase (a i), (a i - b)⁻¹ * (x i - b) := by
  simp only [lowDegreeExtension, map_sum, map_mul, map_prod, map_sub (eval x), eval_C, eval_X]

theorem eval_lowDegreeExtension_of_mem {x : σ → F} (hx : ∀ i, x i ∈ S i) : eval x (lowDegreeExtension S f) = f x := by
  rw [eval_lowDegreeExtension, sum_eq_single_of_mem x (mem_piFinset.2 hx),
    prod_eq_one fun i _ => prod_eq_one fun b hb => inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_mem_erase hb).symm), mul_one]
  intro a _ ha
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  rw [prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.2 ⟨hi.symm, hx i⟩) (by simp)), mul_zero]

theorem degreeOf_lowDegreeExtension_le (j : σ) : degreeOf j (lowDegreeExtension S f) ≤ #(S j) - 1 := by
  refine degreeOf_finsetSum_le fun a ha => (degreeOf_C_mul_le ..).trans <| (degreeOf_prod_le ..).trans ?_
  refine (sum_le_sum fun i _ => (degreeOf_prod_le ..).trans <| sum_le_sum fun b _ => (degreeOf_C_mul_le ..).trans <|
    (degreeOf_sub_le ..).trans (max_le (degreeOf_X_le j i) (by simp))).trans ?_
  simp [card_erase_of_mem (mem_piFinset.1 ha j)]

theorem totalDegree_lowDegreeExtension_le : (lowDegreeExtension S f).totalDegree ≤ ∑ i, (#(S i) - 1) :=
  (totalDegree_le_sum_degreeOf _).trans (sum_le_sum fun i _ => degreeOf_lowDegreeExtension_le S f i)

theorem eq_lowDegreeExtension {p : MvPolynomial σ F} (hp : ∀ i, degreeOf i p < #(S i))
    (h : ∀ x : σ → F, (∀ i, x i ∈ S i) → eval x p = f x) : p = lowDegreeExtension S f := by
  refine sub_eq_zero.1 <| eq_zero_of_eval_zero_at_prod_finset _ S (fun i => ?_) fun x hx => ?_
  · have := hp i
    have := degreeOf_lowDegreeExtension_le S f i
    exact (degreeOf_sub_le ..).trans_lt (by omega)
  · rw [map_sub, h x hx, eval_lowDegreeExtension_of_mem S f hx, sub_self]

/-- The top coefficient in Lagrange's formula for `X ^ k`. -/
private theorem sum_pow_div_prod (T : Finset F) {t k : ℕ} (hT : #T = t + 1) (hk : k ≤ t) :
    ∑ a ∈ T, a ^ k / ∏ b ∈ T.erase a, (a - b) = if t = k then 1 else 0 := by
  have := Lagrange.coeff_eq_sum (Set.injOn_id (T : Set F)) (P := Polynomial.X ^ k)
    (by rw [Polynomial.degree_X_pow, hT]; exact Nat.cast_lt.2 (Nat.lt_succ_of_le hk))
  simpa [hT] using this.symm

/-- A coefficient of top degree, from the values on a grid. -/
theorem coeff_eq_sum_grid (p : MvPolynomial σ F) (t : σ →₀ ℕ) (hp : p.totalDegree ≤ ∑ i, t i)
    (hS : ∀ i, #(S i) = t i + 1) :
    p.coeff t = ∑ a ∈ piFinset S, eval a p / ∏ i, ∏ b ∈ (S i).erase (a i), (a i - b) := by
  simp only [eval_eq', sum_div, mul_div_assoc, ← prod_div_distrib]
  rw [sum_comm]
  simp only [← mul_sum, fun s : σ →₀ ℕ => (prod_univ_sum S fun i a => a ^ s i / ∏ b ∈ (S i).erase a, (a - b)).symm]
  rw [sum_eq_single t _ fun h => by rw [notMem_support_iff.1 h, zero_mul]]
  · simp [sum_pow_div_prod _ (hS _) le_rfl]
  intro s hs hst
  obtain ⟨i, hi⟩ : ∃ i, s i < t i := by
    by_contra! h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hst
    exact (sum_lt_sum (fun i _ => h i) ⟨i, mem_univ i, (h i).lt_of_ne' hi⟩).not_ge ((sum_le_totalDegree hs).trans hp)
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) ((sum_pow_div_prod _ (hS i) hi.le).trans (ite_eq_right hi.ne')))

end Interpolation

/-- **The Combinatorial Nullstellensatz.** If the monomial `t` occurs in `p` and has top degree, then `p` is nonzero
somewhere on every grid whose sides exceed the exponents of `t`. -/
theorem combinatorial_nullstellensatz_of_totalDegree_le (p : MvPolynomial σ F) (t : σ →₀ ℕ) (ht : p.coeff t ≠ 0)
    (hp : p.totalDegree ≤ ∑ i, t i) (S : σ → Finset F) (hS : ∀ i, t i < #(S i)) :
    ∃ x : σ → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 :=
  combinatorial_nullstellensatz_exists_eval_nonzero p t ht
    ((hp.antisymm (sum_le_totalDegree (mem_support_iff.2 ht))).trans t.degree_eq_sum.symm) S hS

end MvPolynomial
