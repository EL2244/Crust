import DeterminantPCP.Tests.Interpolation
import Shared.Algebra.MvPolynomial.Functions

/-!
# Writing a check as a constraint

Every check of the verifier has to take the form `Q₁ (f x₁) + ⋯ + Q₁₁ (f x₁₁) = 0` of Definition 8.1. A check on fewer
points is padded by repeating its last point with the zero polynomial.
-/

noncomputable section

namespace DeterminantPCP

variable {F X Y : Type} [Field F]

variable (F) in
/-- A polynomial of degree at most two in the four coordinates of a symbol. -/
abbrev Quadratic : Type := {Q : (Fin 4 → F) → F // HasDegreeLE Q 2}

/-- A multiple of one coordinate. -/
def multiple (c : F) (b : Fin 4) : Quadratic F :=
  ⟨fun z => c * z b, ((HasDegreeLEIn.coord b).const_mul c).mono (by omega)⟩

@[simp] theorem multiple_apply (c : F) (b : Fin 4) (z : Fin 4 → F) : (multiple c b).val z = c * z b := rfl

/-- The probability that `f` violates a random constraint. -/
def violation (test : Law (QuadraticConstraint F X)) (f : X → Fin 4 → F) : ℝ := test.pr fun c => ¬ c.Holds f

namespace QuadraticConstraint

/-- The same constraint, with the points renamed. -/
def map (E : X → Y) (c : QuadraticConstraint F X) : QuadraticConstraint F Y := ⟨fun i => E (c.point i), c.Q⟩

/-- The constraint `P (f x) + Q (f y) + R (f z) = 0`. -/
def three (x : X) (P : Quadratic F) (y : X) (Q : Quadratic F) (z : X) (R : Quadratic F) : QuadraticConstraint F X where
  point i := if i = 0 then x else if i = 1 then y else z
  Q i := if i = 0 then P else if i = 1 then Q else if i = 2 then R else multiple 0 0

theorem holds_three {x y z : X} {P Q R : Quadratic F} {f : X → Fin 4 → F} :
    (three x P y Q z R).Holds f ↔ P.val (f x) + Q.val (f y) + R.val (f z) = 0 := by
  simp +decide [Holds, three, Fin.sum_univ_succ, add_assoc]

/-- The constraint `f x b = c * f y b'`. -/
def proportional (x : X) (b : Fin 4) (c : F) (y : X) (b' : Fin 4) : QuadraticConstraint F X :=
  three x (multiple 1 b) y (multiple (-c) b') y (multiple 0 0)

theorem holds_proportional {x y : X} {b b' : Fin 4} {c : F} {f : X → Fin 4 → F} :
    (proportional x b c y b').Holds f ↔ f x b = c * f y b' := by
  simp [proportional, holds_three, ← sub_eq_add_neg, sub_eq_zero]

variable [AddCommGroup X] [Module F X]

/-- The constraint that coordinate `b` of `f` has at `x` the value that ten other points of a line predict. -/
def predicted (h : X) (t : Fin 10 → F) (x : X) (b : Fin 4) : QuadraticConstraint F X where
  point := Matrix.vecCons x fun i => x + t i • h
  Q := Matrix.vecCons (multiple 1 b) fun i => multiple (-lagrangeCoeff t i) b

theorem holds_predicted {h x : X} {t : Fin 10 → F} {b : Fin 4} {f : X → Fin 4 → F} :
    (predicted h t x b).Holds f ↔ f x b = predict h t (f · b) x := by
  rw [Holds, Fin.sum_univ_succ]
  simp only [predicted, predict, lagrangeCoeff, Matrix.cons_val_zero, Matrix.cons_val_succ, multiple_apply, one_mul, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero, smul_eq_mul]

end QuadraticConstraint

end DeterminantPCP
