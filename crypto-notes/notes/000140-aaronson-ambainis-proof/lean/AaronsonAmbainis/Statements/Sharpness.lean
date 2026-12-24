import AaronsonAmbainis.Statements.DisjointSupports

/-!
# How far the exponents of Section 9 could improve

Two examples on a grid show that neither the exponent 3 of Corollary 9.2 nor the exponent 4 of Proposition 9.3 can go
below 2.
-/

noncomputable section
namespace AaronsonAmbainis

/-- **The comment after Corollary 9.2.** Some Boolean function of rational degree at most `d` needs `d²` queries. -/
def RationalDegreeGap : Prop :=
  ∀ d : ℕ, ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (p q : (Fin n → Bool) → ℝ),
    HasCubeDegreeLE p d ∧ HasCubeDegreeLE q d ∧ (∀ x, q x ≠ 0 ∧ p x / q x = if f x then 1 else 0) ∧
    ∀ D, Complexity.HasDecisionTree f D → d ^ 2 ≤ D

/-- **Remark 9.5.** For every `d ≥ 2`, and uniform strings over any alphabet with at least two letters, Proposition 9.3
becomes false if the bound on the influences is relaxed to `80 (log₂ d / d)²`. -/
def IncompatiblePolynomials : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nontrivial Y] (d : ℕ), 2 ≤ d →
    ∃ (n : ℕ) (F G : Law (ProductSpace.uniform (Fin n) Y → ℂ)),
      (∀ f ∈ F.support, IsUnitPolynomial d f) ∧ (∀ i, F.ex (influence · i) ≤ 80 * (Real.logb 2 d / d) ^ 2) ∧
      (∀ g ∈ G.support, IsUnitPolynomial d g) ∧ (∀ i, G.ex (influence · i) ≤ 80 * (Real.logb 2 d / d) ^ 2) ∧
      ∀ f ∈ F.support, ∀ g ∈ G.support, ∀ x, f x * g x = 0

end AaronsonAmbainis
