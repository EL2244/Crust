import DegreeFalls.Thresholds.Budgets
import DegreeFalls.Thresholds.Series

/-!
# The two finite sizes

The same steps as for Theorem 1.1, with a table of degrees `(kx, ky)` for the curves. The kernel checks the budgets, and
computes the series by its recurrence.
-/

namespace DegreeFalls
open Finset

variable {M n D : ℕ}

/-- The coefficients of the series in the degrees `d`, `d - 1` and `d - 2`. -/
private def window (M n : ℕ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | d + 1 =>
    let (a, b, c) := window M n d
    (((n - d) * a - (2 * M + d - 1) * b - (2 * M - n + d - 2) * c) / (d + 1), a, b)

private theorem window_eq (M n d : ℕ) :
    window M n d = (predicted M n d, padded (predicted M n) (d - 1), padded (predicted M n) (d - 2)) := by
  induction d with
  | zero => simp [window, padded, predicted_of_lt_two]
  | succ d ih =>
    have next := recurrence_predicted M n (d + 1)
    rw [recurrence, padded_of_eq _ (d + 1) (by omega), padded_of_eq _ d (by omega),
      show (d + 1 - 2 : ℤ) = d - 1 by ring, show (d - 1 - 1 : ℤ) = d - 2 by ring] at next
    simp only [AddMonoidHom.id_apply] at next
    simp only [window, ih, Prod.mk.injEq]
    exact ⟨Int.ediv_eq_of_eq_mul_right (by omega) (by linear_combination -next), (padded_of_eq _ d (by omega)).symm,
      congrArg _ (by omega)⟩

/-- The table lists `(kx, ky)` for `a = 1, 2, …` up to `D / 2`. Beyond that, `x` and `y` change roles. -/
private def curveFor (table : List (ℕ × ℕ)) (a b : ℕ) : ℕ × ℕ := if a ≤ b then table[a - 1]! else table[b - 1]!.swap

/-- What has to be computed for `M` forms in `h + h` variables. Each of the two transfers takes `s` spare forms, and
`64` more pay for the probability. -/
private abbrev Checks (M h proved allowed s : ℕ) (table : List (ℕ × ℕ)) : Prop :=
  (proved + 1) * (∑ i ∈ range (proved + 1), (h + h).descFactorial i / i.factorial) < 2 ^ s ∧
  (∀ a ∈ Ico 1 proved, let b := proved - a; let k := curveFor table a b
    MeetsBudgets (M + (s + 64) + s) h h a b k.1 k.2 (min (k.1 * (h - a - k.2 * b)) (k.2 * (h - b - k.1 * a)))) ∧
  (∀ d ≤ allowed, 0 < (window M (h + h) d).1) ∧ (window M (h + h) (allowed + 1)).1 < 0

private theorem atSize {h proved allowed : ℕ} (s : ℕ) (table : List (ℕ × ℕ))
    (checks : Checks M h proved allowed s table) : AtSize M (h + h) proved allowed := by
  obtain ⟨spare, budgets, positive, negative⟩ := checks
  simp only [window_eq] at positive negative
  rw [← monomialsUpTo_eq_sum_div] at spare
  refine ⟨?_, positive, negative, fun f reg => (reg.predicted_nonneg le_rfl).not_gt negative⟩
  have quadratic : HasQuadraticExample (M + (s + 64)) (h + h) proved := by
    refine hasQuadraticExample_of_bilinear spare fun a b total => ?_
    by_cases zero : a = 0 ∨ b = 0
    · exact ⟨0, Bilinears.regularUpTo_of_zero _ zero⟩
    · rw [show b = proved - a by omega]
      exact MeetsBudgets.hasExample (budgets a (mem_Ico.2 (by omega))) (by omega)
  have few : (monomialsUpTo (h + h) proved : ℝ) ≤ 2 ^ s := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ proved.succ_pos).trans spare.le
  refine quadratic.pr_le.trans ((div_le_div_of_nonneg_right few (by positivity)).trans_eq ?_)
  rw [pow_add, ← div_div, div_self (by positivity)]

/-- **The two finite sizes.** -/
theorem finite_sizes : FiniteSizes :=
  ⟨atSize (h := 5000) 378
    [(705, 111), (463, 107), (365, 105), (301, 103), (269, 103), (243, 103), (221, 103), (203, 103), (195, 105),
      (181, 105), (179, 109), (167, 109), (161, 111), (151, 111), (149, 115), (141, 115), (139, 119), (129, 117),
      (125, 119), (125, 125)] (by decide +kernel),
    atSize (h := 500) 88 [(109, 37), (85, 39), (59, 37), (51, 39), (47, 43)] (by decide +kernel)⟩

end DegreeFalls
