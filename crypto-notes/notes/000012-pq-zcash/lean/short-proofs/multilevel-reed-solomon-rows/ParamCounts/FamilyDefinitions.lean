import Mathlib
/-! Definitions for families of words and the interpolation count. -/
open Finset Polynomial
open scoped Classical
namespace SeedParamCount

/-- The interpolation count: more unknowns than equations in the interpolation step. `n` points, responses of
degree below `N`, agreement `A`, `κ` parameters, words of degree `d₃` in them. -/
def Star (n N A κ d₃ ω d₁ d₂ : ℕ) : Prop :=
  d₁ * d₃ ≤ d₂ ∧ n * (ω + 1).choose 2 * (d₂ + κ).choose κ <
    ∑ j ∈ range (d₁ + 1), (ω * A - (N - 1) * j) * (d₂ - d₃ * j + κ).choose κ

variable {K τ D : Type} [Field K] [Fintype D]

/-- `S(p)` for the pair `p = (a, g)`: the points where `g` fits the word `W(a)`. -/
noncomputable def agr (x : D → K) (W : D → MvPolynomial τ K) (a : τ → K) (g : K[X]) : Finset D :=
  {u | g.eval (x u) = MvPolynomial.eval a (W u)}

/-- `E(X, a, Z)` at a value of the parameters; the outer variable is `Z`. -/
noncomputable def spec (a : τ → K) (E : (MvPolynomial τ K)[X][X]) : K[X][X] :=
  E.map (mapRingHom (MvPolynomial.eval a))

end SeedParamCount
