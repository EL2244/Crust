import Shared.LinearAlgebra.Estimates
/-!
# How a product of forecasts moves in one step

The numbers `M x`, for `x` in `S`, change to `M' x`. Those in `B` drop to zero, and the others move by at most `ζ x`. We
compare the change of their product with its linear part.

This replaces the telescoping sum (4.5). If `B` misses `S`, the difference is of second order. If `B` meets `S` in `r` points, the
linear part takes the product down to zero `r` times, but it can drop to zero only once. That is the gain from repeats.
-/
noncomputable section
open Finset

namespace MirrorTheory
variable {Ω : Type} [DecidableEq Ω] {M M' ζ : Ω → ℝ}

/-- The indicator vector of a set. -/
def ind (B : Finset Ω) : Ω → ℝ := Set.indicator B 1

theorem ind_apply (B : Finset Ω) (x : Ω) : ind B x = if x ∈ B then 1 else 0 := by simp [ind, Set.indicator_apply]

theorem ind_nonneg (B : Finset Ω) (x : Ω) : 0 ≤ ind B x := by rw [ind_apply]; positivity

/-- The change of the product over `S`, to first order. -/
def linearPart (S : Finset Ω) (M M' : Ω → ℝ) : ℝ := ∑ y ∈ S, (M' y - M y) * ∏ z ∈ S.erase y, M z

/-- What the product can lose when two of its factors move at once, not both of them in `B`. -/
def pairLoss (S B : Finset Ω) (ζ : Ω → ℝ) : ℝ := ∑ x ∈ S, ∑ y ∈ S.erase x, (ind B x + 1 / 2 * ζ x) * ζ y

theorem pairLoss_nonneg (S B : Finset Ω) (hζ : ∀ x, 0 ≤ ζ x) : 0 ≤ pairLoss S B ζ :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (by linarith [ind_nonneg B x, hζ x]) (hζ y)

theorem linearPart_insert {S : Finset Ω} {a : Ω} (ha : a ∉ S) :
    linearPart (insert a S) M M' = (M' a - M a) * ∏ z ∈ S, M z + M a * linearPart S M M' := by
  rw [linearPart, sum_insert ha, erase_insert ha, linearPart, mul_sum]
  refine congrArg _ (sum_congr rfl fun y hy => ?_)
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hy ha).symm, prod_insert (by simp [ha])]
  ring

/-- Taylor's theorem for a product. -/
theorem prod_taylor (hM : ∀ x, M x ∈ Set.Icc 0 1) (hM' : ∀ x, M' x ∈ Set.Icc 0 1) (S : Finset Ω)
    (near : ∀ x ∈ S, |M' x - M x| ≤ ζ x) :
    |∏ x ∈ S, M' x - ∏ x ∈ S, M x - linearPart S M M'| ≤ ((∑ x ∈ S, ζ x) ^ 2 - ∑ x ∈ S, ζ x ^ 2) / 2 := by
  have abs_le_one {t : ℝ} (h : t ∈ Set.Icc 0 1) : |t| ≤ 1 := (abs_of_nonneg h.1).trans_le h.2
  induction S using Finset.induction_on with
  | empty => simp [linearPart]
  | insert a S ha ih =>
    obtain ⟨near_a, near⟩ := (forall_mem_insert _ _ _).1 near
    have first := (Real.abs_prod_sub_prod_le_sum S (fun x _ => abs_le_one (hM' x)) fun x _ => abs_le_one (hM x)).trans
      (sum_le_sum near)
    rw [prod_insert ha, prod_insert ha, linearPart_insert ha, sum_insert ha, sum_insert ha]
    calc _ = |M a * (∏ x ∈ S, M' x - ∏ x ∈ S, M x - linearPart S M M') + (M' a - M a) * (∏ x ∈ S, M' x - ∏ x ∈ S, M x)| :=
          congrArg _ (by ring)
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        linarith [mul_le_mul (abs_le_one (hM a)) (ih near) (abs_nonneg _) zero_le_one,
          mul_le_mul near_a first (abs_nonneg _) ((abs_nonneg _).trans near_a)]

/-- The product moves by its linear part, plus the gain from repeats, less the loss from pairs. -/
theorem prod_drift (hM : ∀ x, M x ∈ Set.Icc 0 1) (hM' : ∀ x, M' x ∈ Set.Icc 0 1) (hζ : ∀ x, 0 ≤ ζ x) (S B : Finset Ω)
    (dropped : ∀ x ∈ B, M' x = 0) (near : ∀ x ∉ B, |M' x - M x| ≤ ζ x) :
    ∏ x ∈ S, M x + linearPart S M M' + (#(S ∩ B) - 1 : ℕ) * ∏ x ∈ S, M x - pairLoss S B ζ ≤ ∏ x ∈ S, M' x := by
  obtain miss | ⟨a, ha⟩ := (S ∩ B).eq_empty_or_nonempty
  · have outside (x) (hx : x ∈ S) : x ∉ B := fun h => notMem_empty x (miss ▸ mem_inter.2 ⟨hx, h⟩)
    have loss : pairLoss S B ζ = ((∑ x ∈ S, ζ x) ^ 2 - ∑ x ∈ S, ζ x ^ 2) / 2 := by
      rw [sq, sum_mul, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun x hx => ?_
      rw [← mul_sum, sum_erase_eq_sub hx, ind_apply, ite_eq_right (outside x hx)]
      ring
    have := abs_le.1 (prod_taylor hM hM' S fun x hx => near x (outside x hx))
    simp only [miss, card_empty, Nat.zero_sub, Nat.cast_zero]
    linarith [this.1]
  · have linear : linearPart S M M' ≤ ∑ _y ∈ S ∩ B, -∏ x ∈ S, M x + ∑ y ∈ S \ B, ζ y := by
      rw [linearPart, ← sum_sdiff (inter_subset_left (s₂ := B)), sdiff_inter_self_left, add_comm]
      refine add_le_add (sum_le_sum fun y hy => ?_) (sum_le_sum fun y hy => ?_)
      · rw [dropped y (mem_inter.1 hy).2, zero_sub, neg_mul, mul_prod_erase _ _ (mem_inter.1 hy).1]
      · exact (mul_le_mul (abs_le.1 (near y (mem_sdiff.1 hy).2)).2 (prod_le_one₀ (fun x _ => (hM x).1) fun x _ => (hM x).2)
          (prod_nonneg fun x _ => (hM x).1) (hζ y)).trans_eq (mul_one _)
    obtain ⟨haS, haB⟩ := mem_inter.1 ha
    have loss := calc ∑ y ∈ S \ B, ζ y
        ≤ ∑ y ∈ S.erase a, ζ y := sum_le_sum_of_subset_of_nonneg (fun y hy => by simp at hy ⊢; grind) fun y _ _ => hζ y
      _ ≤ ∑ y ∈ S.erase a, (ind B a + 1 / 2 * ζ a) * ζ y :=
        sum_le_sum fun y _ => le_mul_of_one_le_left (hζ y) (by rw [ind_apply, ite_eq_left haB]; linarith [hζ a])
      _ ≤ pairLoss S B ζ := single_le_sum (f := fun x => ∑ y ∈ S.erase x, (ind B x + 1 / 2 * ζ x) * ζ y)
        (fun x _ => sum_nonneg fun y _ => mul_nonneg (by linarith [ind_nonneg B x, hζ x]) (hζ y)) haS
    rw [sum_const, nsmul_eq_mul] at linear
    rw [Nat.cast_sub (card_pos.2 ⟨a, ha⟩), Nat.cast_one]
    linarith [prod_nonneg fun x (_ : x ∈ S) => (hM' x).1]

end MirrorTheory
