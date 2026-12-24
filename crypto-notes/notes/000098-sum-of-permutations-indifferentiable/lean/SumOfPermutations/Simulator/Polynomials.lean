import Shared.Probability.Basic

/-!
# Polynomials as random monomials (Section 3.3)

A polynomial whose coefficients have absolute sum at most 1 is the mean of a random monomial with coefficient `±1`. We
identify the two. Where the paper returns `0`, we return a fair sign.
-/

noncomputable section
namespace SumOfPermutations

/-- A sign, where `true` is `+`, and a list of unknowns. -/
abbrev Monomial (ι : Type) : Type := Bool × List ι

abbrev Poly (ι : Type) : Type := Law (Monomial ι)

variable {ι : Type}

def Monomial.mul (m m' : Monomial ι) : Monomial ι := (m.1 == m'.1, m.2 ++ m'.2)

namespace Poly

def one : Poly ι := .pure (true, [])
def var (i : ι) : Poly ι := .pure (true, [i])
def neg (p : Poly ι) : Poly ι := p.map fun m => (!m.1, m.2)
def mul (p p' : Poly ι) : Poly ι := p.bind fun m => p'.map m.mul

/-- `c p + (1 - c) p'`. -/
def mix (c : ℝ) (p p' : Poly ι) : Poly ι := (coin c).bind fun heads => if heads then p else p'

/-- `(a p + b p') / (a + b)`. -/
def blend (a : ℚ) (p : Poly ι) (b : ℚ) (p' : Poly ι) : Poly ι := mix (a / (a + b) : ℚ) p p'

def zero : Poly ι := blend 1 one 1 (neg one)

/-- `c p`. -/
def scale (c : ℝ) (p : Poly ι) : Poly ι := mix c p zero

end Poly

/-- Replace the first unknown of a monomial by a random monomial from the right side of its equation. -/
def Monomial.expand (rule : ι → Poly ι) : Monomial ι → Poly ι
  | (sign, []) => .pure (sign, [])
  | (sign, i :: rest) => (rule i).map (·.mul (sign, rest))

end SumOfPermutations
