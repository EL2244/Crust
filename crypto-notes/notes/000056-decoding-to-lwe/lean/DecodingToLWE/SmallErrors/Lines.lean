import Mathlib
import Shared.Probability.Basic

/-! # One large error as many small ones (Section 2.2)

The equations are arranged in planes, and every line gets an unknown of its own. Raising the unknowns of `v` lines through a
point cancels an error `v` at that point. It leaves an error of size 1 on the rest of these lines, and never more, because two
lines meet only once.

    · · · · ·       · · 1 · 1       · · 1 · 1
    · · · · ·       · · 1 1 ·       · · 1 1 ·
    · · 3 · ·   +   1 1 · 1 1   =   1 1 3 1 1
    · · · · ·       · 1 1 · ·       · 1 1 · ·
    · · · · ·       1 · 1 · ·       1 · 1 · ·
    large error     small errors    three lines

The unknowns are uniform before and after. So equations with a few large errors have *exactly* the same distribution as equations
with many small ones. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical Matrix
variable {Z : Type} {d Q : ℕ}

/-! ## Points and lines -/

/-- An equation is named by a plane and two coordinates modulo `d`. -/
abbrev Point (Z : Type) (d : ℕ) := Z × ZMod d × ZMod d

/-- A line is named by one of `Q` directions, a plane and an intercept. -/
abbrev Line (Z : Type) (d Q : ℕ) := Fin Q × Z × ZMod d

/-- The plane and the intercept of the line through `P` in direction `i`. -/
def through (P : Point Z d) (i : Fin Q) : Z × ZMod d := (P.1, P.2.2 + (i.val : ZMod d) * P.2.1)

/-- The matrix Λ, whose columns are the indicator vectors of the lines. -/
def lines : Matrix (Point Z d) (Line Z d Q) (ZMod Q) := fun P a => if through P a.1 = a.2 then 1 else 0

/-- **Two lines meet only once.** -/
theorem meet_once (prime : d.Prime) (le : Q ≤ d) {P X : Point Z d} (ne : X ≠ P) {i j : Fin Q}
    (hi : through X i = through P i) (hj : through X j = through P j) : i = j := by
  have := Fact.mk prime
  obtain ⟨plane, hi⟩ := Prod.mk.inj hi
  obtain ⟨-, hj⟩ := Prod.mk.inj hj
  have product : ((i.val : ZMod d) - j.val) * (X.2.1 - P.2.1) = 0 := by linear_combination hi - hj
  rcases mul_eq_zero.1 product with slopes | points
  · exact Fin.ext (CharP.natCast_injOn_Iio (ZMod d) d (i.2.trans_le le) (j.2.trans_le le) (sub_eq_zero.1 slopes))
  · exact absurd (Prod.ext plane (Prod.ext (sub_eq_zero.1 points) (by linear_combination hi - (i.val : ZMod d) * points))) ne

/-! ## Cancelling one error -/

/-- The lines through `P` in the first `v` directions. -/
def pencil (P : Point Z d) (v : ZMod Q) : Line Z d Q → ZMod Q :=
  fun a => if a.1.val < v.val ∧ a.2 = through P a.1 then 1 else 0

/-- What is left at the point `X` when these lines cancel an error `v` at `P`: the number of them that pass through `X`, and
nothing at `P` itself. -/
def smallErrors (P : Point Z d) (v : ZMod Q) (X : Point Z d) : ℕ :=
  ∑ i : Fin Q, if i.val < v.val ∧ X ≠ P ∧ through X i = through P i then 1 else 0

/-- **The errors that are left are 0 or 1.** -/
theorem smallErrors_le_one (prime : d.Prime) (le : Q ≤ d) (P X : Point Z d) (v : ZMod Q) : smallErrors P v X ≤ 1 := by
  refine Finset.sum_le_one_iff.2 fun i j _ _ hi hj => ?_
  have onFirst := (ite_ne_right_iff.1 hi).1
  have onSecond := (ite_ne_right_iff.1 hj).1
  exact ⟨meet_once prime le onFirst.2.1 onFirst.2.2 onSecond.2.2, ite_eq_left onFirst⟩

variable [Fintype Z] [NeZero d] [NeZero Q]

/-- **Figure 1.** The sum of `v` lines through `P` is the small errors plus the large error `v` at `P`. -/
theorem lines_pencil (P X : Point Z d) (v : ZMod Q) :
    (lines *ᵥ pencil P v) X = (smallErrors P v X : ZMod Q) + if X = P then v else 0 := by
  simp only [mulVec, dotProduct, lines, pencil]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smallErrors]
  by_cases centre : X = P <;> simp [centre, Fin.card_filter_val_lt, v.val_lt.le]

/-! ## The second explanation -/

/-- The small errors that are left when each of the errors `ν` is cancelled by its own pencil. -/
def spread (ν : Point Z d → ZMod Q) (X : Point Z d) : ZMod Q := ∑ P, (smallErrors P (ν P) X : ZMod Q)

/-- **The same equations have two explanations**, one with the large errors and one with the small. The change of unknowns
occurs only in this proof, so nobody has to know where the large errors are. -/
theorem two_explanations (ν : Point Z d → ZMod Q) :
    (law fun g : Line Z d Q → ZMod Q => lines *ᵥ g - ν) = law fun g : Line Z d Q → ZMod Q => lines *ᵥ g + spread ν := by
  have pencils : lines *ᵥ ∑ P, pencil P (ν P) = spread ν + ν := funext fun X => by
    simp [mulVec_sum, Finset.sum_apply, lines_pencil, Finset.sum_add_distrib, spread]
  rw [← law_comp (law_add_right (∑ P, pencil P (ν P))) fun g => lines *ᵥ g - ν]
  exact law_congr fun g => by rw [mulVec_add, pencils]; abel

end DecodingToLWE.Lines
