import MinimumBisection.Equations

/-!
# The gadget (Section 2 and Lemma 8.1)

An edge can only ask its ends to agree, so a cut cannot count violated parity equations on their own. The gadget charges
half an edge for a violation, and also half an edge for every pair of variables that lie on opposite sides.
-/

noncomputable section

namespace MinimumBisection

open Finset

variable {n w : ℕ} {a : ZMod 2} {U : Type}

/-- The numbers of ones that violate an equation of arity `n` with right side `a`. The gadget has an auxiliary vertex for
each such `i`, with an edge to every variable, `i` edges to anchor 0 and `n - i` edges to anchor 1. -/
def violatingCounts (n : ℕ) (a : ZMod 2) : Finset ℕ := {i ∈ range (n + 1) | i % 2 ≠ a.val}

/-- The cost `ψ` of the gadget when `w` variables are on side 1, and each auxiliary vertex is on the better side. -/
def gadgetCost (n : ℕ) (a : ZMod 2) (w : ℕ) : ℕ := ∑ i ∈ violatingCounts n a, min (w + (n - i)) (n - w + i)

theorem le_of_mem_violatingCounts {i : ℕ} (h : i ∈ violatingCounts n a) : i ≤ n :=
  Nat.le_of_lt_succ (mem_range.1 (mem_filter.1 h).1)

private theorem card_violating_below (a : ZMod 2) (w : ℕ) : #{i ∈ range w | i % 2 ≠ a.val} = (w + a.val) / 2 := by
  have := a.val_lt
  rw [card_filter]
  induction w with
  | zero => rw [sum_range_zero]; omega
  | succ w ih => rw [sum_range_succ, ih]; split_ifs <;> omega

theorem card_violatingCounts_le (n : ℕ) (a : ZMod 2) : #(violatingCounts n a) ≤ n / 2 + 1 := by
  have := a.val_lt
  rw [violatingCounts, card_violating_below]
  omega

/-- Moving one more variable to side 1 saves an edge at each auxiliary vertex `i ≤ w`, and costs one at each of the others. -/
theorem gadgetCost_succ (lt : w < n) :
    gadgetCost n a (w + 1) + 2 * ((w + 1 + a.val) / 2) = gadgetCost n a w + (n + 1 + a.val) / 2 := by
  have below : (w + 1 + a.val) / 2 = #{i ∈ violatingCounts n a | i ≤ w} := by
    rw [← card_violating_below]
    congr 1
    ext i
    simp only [violatingCounts, mem_filter, mem_range]
    omega
  rw [below, ← card_violating_below, ← violatingCounts, card_filter, card_eq_sum_ones, gadgetCost, gadgetCost, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := le_of_mem_violatingCounts hi
  split_ifs <;> omega

/-- **Formula (2.1).** The cost is a constant, plus half the number of separated pairs, plus a half for a violation. -/
theorem gadgetCost_eq (even : Even n) (le : w ≤ n) : (gadgetCost n a w : ℝ) =
    (gadgetCost n a 0 - a.val / 2) + w * (n - w) / 2 + ((w + a.val) % 2 : ℕ) / 2 := by
  have bit := a.val_lt
  induction w with
  | zero => rw [zero_add, Nat.mod_eq_of_lt bit, Nat.cast_zero]; ring
  | succ w ih =>
    have step : 2 * gadgetCost n a (w + 1) + 2 * w + 1 + (w + a.val) % 2 =
        2 * gadgetCost n a w + n + (w + 1 + a.val) % 2 := by
      have := gadgetCost_succ (a := a) le
      have := Nat.even_iff.1 even
      omega
    have step := congrArg (Nat.cast (R := ℝ)) step
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at step ⊢
    linear_combination step / 2 + ih (Nat.le_of_succ_le le)

/-- The constant `c` of Lemma 8.1. -/
def gadgetConstant (n : ℕ) (a : ZMod 2) : ℚ := gadgetCost n a 0 + n * (n - 1) / 8 - a.val / 2

theorem gadgetConstant_cast (n : ℕ) (a : ZMod 2) :
    (gadgetConstant n a : ℝ) = gadgetCost n a 0 + n * (n - 1) / 8 - a.val / 2 := by
  rw [gadgetConstant]
  generalize a.val = v
  push_cast
  rfl

theorem gadgetConstant_nonneg (two : 2 ≤ n) (a : ZMod 2) : 0 ≤ (gadgetConstant n a : ℝ) := by
  have bit := a.val_lt
  have mem : 1 - a.val ∈ violatingCounts n a := mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
  have le : a.val ≤ gadgetCost n a 0 :=
    le_trans (by omega) (single_le_sum (f := fun i => min (0 + (n - i)) (n - 0 + i)) (fun _ _ => Nat.zero_le _) mem)
  rw [gadgetConstant_cast]
  linarith [(Nat.cast_le (α := ℝ)).2 le, Nat.cast_nonneg (α := ℝ) a.val, card_pairs n, Nat.cast_nonneg (α := ℝ) #(pairs n)]

/-- The constant is at most the cost of an even split. -/
theorem gadgetConstant_le (even : Even n) (a : ZMod 2) : (gadgetConstant n a : ℝ) ≤ ((n / 2 + 1) * n : ℕ) := by
  have ⟨h, half⟩ := even
  have le : gadgetCost n a h ≤ (n / 2 + 1) * n :=
    (sum_le_card_nsmul _ _ n fun i hi => by have := le_of_mem_violatingCounts hi; omega).trans
      (Nat.mul_le_mul_right n (card_violatingCounts_le n a))
  have split := gadgetCost_eq (a := a) (w := h) even (by omega)
  have double : (n : ℝ) = h + h := mod_cast half
  rw [gadgetConstant_cast]
  rw [double] at split ⊢
  linarith [(Nat.cast_le (α := ℝ)).2 le, Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) ((h + a.val) % 2)]

/-- The number of variables of an equation that are on side 1. -/
def ones (A : U → ZMod 2) (E : Equation n U) : ℕ := #{i | A (E.var i) = 1}

theorem ones_le (A : U → ZMod 2) (E : Equation n U) : ones A E ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)

open Classical in
/-- **Lemma 8.1.** -/
theorem gadgetCost_ones (even : Even n) (A : U → ZMod 2) (E : Equation n U) : (gadgetCost n E.rhs (ones A E) : ℝ) =
    gadgetConstant n E.rhs - (∑ p ∈ pairs n, bitSign (A (E.var p.1) + A (E.var p.2))) / 4 +
      (if Violates A E then 1 else 0) / 2 := by
  have signs : ∑ i, bitSign (A (E.var i)) = n - 2 * ones A E := by
    have sign (b : ZMod 2) : bitSign b = 1 - 2 * if b = 1 then 1 else 0 := by rw [bitSign_zmod]; split_ifs <;> norm_num
    simp only [sign, sum_sub_distrib, ← mul_sum]
    simp [ones]
  have separated := sum_pairs_mul fun i => bitSign (A (E.var i))
  simp only [signs, bitSign_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← bitSign_add] at separated
  have violation : (if Violates A E then 1 else 0 : ℝ) = ((ones A E + E.rhs.val) % 2 : ℕ) := by
    have parity : Violates A E ↔ (ones A E + E.rhs.val) % 2 = 1 := by
      have := E.rhs.val_lt
      rw [Violates, Complexity.F2.sum_eq_card, ← (ZMod.val_injective 2).ne_iff, ZMod.val_natCast, ← ones]
      omega
    rcases Nat.mod_two_eq_zero_or_one (ones A E + E.rhs.val) with h | h <;> simp [parity, h]
  rw [gadgetCost_eq even (ones_le A E), gadgetConstant_cast, violation]
  linear_combination separated / 8

end MinimumBisection
