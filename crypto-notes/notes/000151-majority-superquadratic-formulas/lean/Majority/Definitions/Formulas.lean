import Majority.Definitions.Functions
import Shared.Complexity.Definitions.Formula
import Shared.Algebra.MvPolynomial.Defs

/-!
# Three kinds of formula size

A `DeMorganFormula` of the shared library is a binary tree of AND and OR gates whose leaves are literals or constants.
Its size is the number of literals, so a constant function has size 0. The three minima below are attained: this is the
statement `SizesAreAttained`.
-/

namespace Majority
open Complexity

variable {ι : Type}

/-- L(f), the least size of a formula for `f`. -/
noncomputable def L (f : BoolFn ι) : ℕ := sInf {s | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.size = s}

/-- The least size of a monotone formula for the monotone function `f`. -/
noncomputable def Lmon (f : BoolFn ι) : ℕ := sInf {s | ∃ F : DeMorganFormula ι, F.IsMonotone ∧ F.eval = f ∧ F.size = s}

/-- A formula with parity leaves has a set of variables at each leaf, which stands for the parity of that set. -/
def evalParities (F : DeMorganFormula (Finset ι)) : BoolFn ι := fun x => F.eval fun S => parity S x

/-- L^⊕(f), the least size of a formula with parity leaves for `f`. -/
noncomputable def Lxor (f : BoolFn ι) : ℕ := sInf {s | ∃ F, evalParities F = f ∧ F.size = s}

/-- The weight of a polynomial is the sum of the absolute values of its coefficients. -/
noncomputable def weight (a : MvPolynomial ι ℝ) : ℝ := ∑ s ∈ a.support, |a.coeff s|

end Majority
