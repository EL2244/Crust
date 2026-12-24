import Shared.Algebra.MvPolynomial.Defs
import Shared.Probability.Definitions

/-! # Probabilistic polynomials -/

noncomputable section

namespace Complexity

variable {ι : Type}

/-- A random polynomial of degree at most `D` over `R` equals `f x`, written as 0 or 1, at each input `x`, except with
probability `ε`. -/
def HasProbPolynomial (R : Type) [CommRing R] (f : (ι → Bool) → Bool) (D : ℕ) (ε : ℝ) : Prop :=
  ∃ μ : Law ((ι → Bool) → R), (∀ P ∈ μ.support, HasCubeDegreeLE P D) ∧ ∀ x, (μ.pr fun P => P x ≠ if f x then 1 else 0) ≤ ε

/-- With the values 0 and 1, the function `f` is exactly a polynomial of degree at most `D` modulo `p`. For `p = 0` this is over
the integers, and for `p = 1` it says nothing. -/
def DegreeModLE (p : ℕ) (f : (ι → Bool) → Bool) (D : ℕ) : Prop := HasCubeDegreeLE (fun x => if f x then (1 : ZMod p) else 0) D

/-- A probabilistic polynomial modulo `p` that takes only the values 0 and 1, even where it is wrong. This asks for more than
`HasProbPolynomial`, which is the notion to use in a lower bound. -/
def HasBooleanProbPolynomial (p : ℕ) (f : (ι → Bool) → Bool) (D : ℕ) (ε : ℝ) : Prop :=
  ∃ μ : Law ((ι → Bool) → Bool), (∀ g ∈ μ.support, DegreeModLE p g D) ∧ ∀ x, (μ.pr fun g => g x ≠ f x) ≤ ε

end Complexity
