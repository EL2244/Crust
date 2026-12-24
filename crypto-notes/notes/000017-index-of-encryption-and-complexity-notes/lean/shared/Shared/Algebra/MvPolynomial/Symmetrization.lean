import Shared.Algebra.MvPolynomial.Cube
import Shared.Algebra.MvPolynomial.Homogeneous
import Shared.Algebra.MvPolynomial.Lines

/-!
# Symmetrization

Values of the elementary symmetric polynomials, and two ways to turn a function of degree `d` on the cube into a polynomial
of degree `d` in one variable: average over the strings of a given weight (Minsky and Papert), or over independent biased
bits.
-/

noncomputable section

open Finset

variable {σ R F : Type*} [Fintype σ] [CommRing R] {d k : ℕ}

namespace MvPolynomial

theorem eval_esymm (x : σ → R) : eval x (esymm σ R k) = ∑ S ∈ powersetCard k univ, ∏ i ∈ S, x i := by simp [esymm]
theorem isMultilinear_esymm : (esymm σ R k).IsMultilinear := .sum fun S _ => isMultilinear_prod_X S

theorem isHomogeneous_esymm : (esymm σ R k).IsHomogeneous k :=
  .sum _ _ _ fun S hS => by
    rw [prod_X_eq_monomial]; exact isHomogeneous_monomial _ ((sum_setExponents S).trans (mem_powersetCard.1 hS).2)

theorem totalDegree_esymm_le : (esymm σ R k).totalDegree ≤ k := isHomogeneous_esymm.totalDegree_le

theorem eval_cubePoint_esymm (x : σ → Bool) : eval (cubePoint x) (esymm σ R k) = (#{i | x i}).choose k := by
  simp only [eval_esymm, prod_cubePoint, sum_boole, ← card_powersetCard]
  congr 2; ext S; simp [subset_iff, and_comm]

end MvPolynomial

variable [DecidableEq σ]

/-- The mean of a function of degree `d` on independent bits of bias `t` is a polynomial of degree `d` in `t`. -/
theorem HasCubeDegreeLE.exists_polynomial_in_bias {f : (σ → Bool) → R} (hf : HasCubeDegreeLE f d) :
    ∃ g : Polynomial R, g.natDegree ≤ d ∧ ∀ t, g.eval t = ∑ x, f x * ∏ i, if x i then t else 1 - t :=
  ⟨MvPolynomial.restrictLine 0 1 (MvPolynomial.multilinearExtension f),
    (MvPolynomial.natDegree_restrictLine_le ..).trans (hasCubeDegreeLE_iff_totalDegree_le.1 hf),
    by simp [MvPolynomial.eval_multilinearExtension]⟩

/-- The strings of weight `k` that are one on `S` are a fraction `∏ (k - j) / (n - j)`, over `j < |S|`, of all. -/
theorem sum_prod_cubePoint_mul_prod_sub (S : Finset σ) (k : ℕ) :
    (∑ x : σ → Bool with #{i | x i} = k, ∏ i ∈ S, (cubePoint x i : R)) * ∏ j ∈ range #S, ((Fintype.card σ : R) - j) =
      (Fintype.card σ).choose k * ∏ j ∈ range #S, ((k : R) - j) := by
  have fall (n m : ℕ) : ∏ j ∈ range m, ((n : R) - j) = n.descFactorial m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ih, Nat.descFactorial_succ]
      obtain h | h := le_or_gt m n
      · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]
      · simp [Nat.descFactorial_eq_zero_iff_lt.2 h]
  have sum_eq : ∑ x : σ → Bool with #{i | x i} = k, ∏ i ∈ S, (cubePoint x i : R) =
      #{x : σ → Bool | #{i | x i} = k ∧ ∀ i ∈ S, x i} := by
    rw [← sum_boole, sum_filter]
    exact sum_congr rfl fun x _ => by rw [prod_cubePoint]; split_ifs <;> tauto
  rw [sum_eq, fall, fall, ← Nat.cast_mul, ← Nat.cast_mul]
  refine congrArg Nat.cast ?_
  have sub {x : σ → Bool} (h : ∀ i ∈ S, x i) : S ⊆ ({i | x i} : Finset σ) := fun i hi => by simp [h i hi]
  obtain h | h := lt_or_ge k #S
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h, filter_false_of_mem]
    exacts [by simp, fun x _ hx => h.not_ge (hx.1 ▸ card_le_card (sub hx.2))]
  have count : #{x : σ → Bool | #{i | x i} = k ∧ ∀ i ∈ S, x i} = (Fintype.card σ - #S).choose (k - #S) := by
    rw [← card_compl, ← card_powersetCard]
    refine card_nbij' (fun x => ({i | x i} : Finset σ) \ S) (fun T i => i ∈ T ∪ S) (fun x hx => ?_) (fun T hT => ?_)
      (fun x hx => ?_) fun T hT => ?_
    · obtain ⟨rfl, hS⟩ := (mem_filter.1 hx).2
      exact mem_powersetCard.2 ⟨fun i hi => mem_compl.2 (mem_sdiff.1 hi).2, card_sdiff_of_subset (sub hS)⟩
    · obtain ⟨hT, e⟩ := mem_powersetCard.1 hT
      refine mem_filter.2 ⟨mem_univ _, ?_, fun i hi => by simp [hi]⟩
      rw [← Nat.sub_add_cancel h, ← e, ← card_union_of_disjoint (disjoint_left.2 fun i hi => mem_compl.1 (hT hi))]
      congr 1; ext; simp
    · exact funext fun i => by by_cases hi : i ∈ S <;> simp [hi, (mem_filter.1 hx).2.2 i]
    · ext i; have := @(mem_powersetCard.1 hT).1 i; simp at this ⊢; tauto
  simp only [count, Nat.descFactorial_eq_factorial_mul_choose]
  rw [mul_left_comm (Nat.choose _ k), Nat.choose_mul h]; ring

/-- **Minsky–Papert.** The mean of a function of degree `d` on the strings of weight `k` is a polynomial of degree `d` in
`k`. -/
theorem HasCubeDegreeLE.exists_polynomial_in_weight [Field F] [CharZero F] {f : (σ → Bool) → F}
    (hf : HasCubeDegreeLE f d) : ∃ g : Polynomial F, g.natDegree ≤ d ∧
      ∀ k : ℕ, ∑ x : σ → Bool with #{i | x i} = k, f x = (Fintype.card σ).choose k * g.eval (k : F) := by
  obtain ⟨c, hc⟩ := hasCubeDegreeLE_iff_exists_sum.1 hf
  refine ⟨∑ S : Finset σ with #S ≤ d, Polynomial.C (c S / ∏ j ∈ range #S, ((Fintype.card σ : F) - j)) *
    ∏ j ∈ range #S, (Polynomial.X - Polynomial.C (j : F)), ?_, fun k => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS => (Polynomial.natDegree_C_mul_le _ _).trans <|
      (Polynomial.natDegree_prod_le _ _).trans ?_
    simp only [Polynomial.natDegree_X_sub_C]; simpa using hS
  · simp only [hc, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, mul_sum]
    refine sum_comm.trans (sum_congr rfl fun S _ => ?_)
    have : ∏ j ∈ range #S, ((Fintype.card σ : F) - j) ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (Nat.cast_injective.ne ((mem_range.1 hj).trans_le (card_le_univ S)).ne')
    rw [← mul_sum, eq_div_of_mul_eq this (sum_prod_cubePoint_mul_prod_sub S k)]; ring
