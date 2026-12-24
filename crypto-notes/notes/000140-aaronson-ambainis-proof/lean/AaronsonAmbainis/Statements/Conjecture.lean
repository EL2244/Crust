import Mathlib

/-!
# The conjecture as Aaronson and Ambainis posed it

This file uses nothing but Mathlib, in which `𝔼 x ∈ s, f x` is the average of `f` over the finite set `s`.
-/

noncomputable section
namespace AaronsonAmbainis
open Function
open scoped BigOperators

/-- The Boolean cube `{0, 1}ⁿ`. -/
def booleanCube (n : ℕ) : Finset (Fin n → ℝ) := Fintype.piFinset fun _ => {0, 1}

/-- **The Aaronson–Ambainis conjecture.** If a polynomial of degree `d` maps the cube into `[0, 1]` with variance at least
`ε`, then one of its variables has influence at least `(ε / d)^O(1)`. -/
def AaronsonAmbainisConjecture : Prop :=
  ∃ C : ℕ, ∀ (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) (ε : ℝ),
    1 ≤ d → p.totalDegree ≤ d → (∀ x ∈ booleanCube n, p.eval x ∈ Set.Icc 0 1) →
    0 < ε → ε ≤ 𝔼 x ∈ booleanCube n, (p.eval x - 𝔼 y ∈ booleanCube n, p.eval y) ^ 2 →
    ∃ i, (ε / d) ^ C ≤ 𝔼 x ∈ booleanCube n, (p.eval x - p.eval (update x i (1 - x i))) ^ 2

end AaronsonAmbainis
