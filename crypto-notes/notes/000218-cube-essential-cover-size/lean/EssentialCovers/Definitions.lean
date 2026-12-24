import Mathlib

/-!
# Definitions

Theorem 1.1 uses only the first part of this file. The coefficients lie in a field `K`, which in that theorem is `ℝ`. The `n`
variables are `y 0, …, y (n - 1)`.
-/

noncomputable section

open Finset

namespace EssentialCovers

variable {K : Type*} [Field K] {n : ℕ}

/-! ## Essential covers -/

variable (K n) in
/-- The cube `{0, 1}ⁿ`. Its points are called vertices. -/
def cube : Set (Fin n → K) := {y | ∀ i, y i = 0 ∨ y i = 1}

/-- A linear equation in `n` variables, given by its coefficients and its right-hand side. -/
structure Equation (K : Type*) (n : ℕ) where
  coeff : Fin n → K
  rhs : K

/-- The point `y` satisfies the equation. -/
def Equation.Holds (e : Equation K n) (y : Fin n → K) : Prop := ∑ i, e.coeff i * y i = e.rhs

/-- Every vertex satisfies at least one of the equations `C`. -/
def IsCover (C : Finset (Equation K n)) : Prop := ∀ y ∈ cube K n, ∃ e ∈ C, e.Holds y

/-- An essential cover of the cube, with each hyperplane given by an equation. Its size is `#C`: a second equation for the same
hyperplane would be redundant. -/
structure IsEssentialCover (C : Finset (Equation K n)) : Prop where
  /-- Each equation has a nonzero coefficient, so that it defines a hyperplane. -/
  hyperplanes : ∀ e ∈ C, ∃ i, e.coeff i ≠ 0
  /-- The hyperplanes cover the cube. -/
  isCover : IsCover C
  /-- No proper subset covers the cube. -/
  irredundant : ∀ D ⊂ C, ¬ IsCover D
  /-- Every variable has a nonzero coefficient in some equation. -/
  every_variable : ∀ i, ∃ e ∈ C, e.coeff i ≠ 0

/-! ## The construction of Linial and Radhakrishnan -/

/-- Lean asks for this before it will build finite sets of equations. -/
instance : DecidableEq (Equation K n) := Classical.decEq _

/-- The equation `y 0 + ⋯ + y (n - 1) = c`. -/
def sumEquation (c : K) : Equation K n := ⟨fun _ => 1, c⟩

/-- The equation `y (2k) - y (2k + 1) = 0`. If `y (2k)` is the last variable, this reads `y (2k) = 0`. -/
def pairEquation (k : ℕ) : Equation K n := ⟨fun i => if i.val = 2 * k then 1 else if i.val = 2 * k + 1 then -1 else 0, 0⟩

variable (K n) in
/-- There are `r = ⌈n/2⌉` pairs of bits. Either the two bits of some pair are equal, or the sum of all the bits is `r`. If a bit
is left over, its partner is a constant `0`. -/
def pairing : Finset (Equation K n) :=
  let r := (n + 1) / 2
  insert (sumEquation (r : K)) ((range r).image pairEquation)

/-! ## Crowded sets -/

open Classical in
/-- The variables that an equation involves: those with a nonzero coefficient. -/
def Equation.vars (e : Equation K n) : Finset (Fin n) := {i | e.coeff i ≠ 0}

/-- `N(J)`: the variables that the equations `J` involve between them. -/
def involved (J : Finset (Equation K n)) : Finset (Fin n) := J.biUnion Equation.vars

/-- A set of `k` equations is crowded if they involve at most `2k - 2` variables. The empty set is not crowded. -/
def Crowded (J : Finset (Equation K n)) : Prop := #(involved J) + 2 ≤ 2 * #J

/-! ## The product of the equations -/

/-- The polynomial `ℓ - α` of the equation `ℓ = α`. -/
def Equation.polynomial (e : Equation K n) : MvPolynomial (Fin n) K :=
  (∑ i, MvPolynomial.C (e.coeff i) * MvPolynomial.X i) - MvPolynomial.C e.rhs

/-- The product `(ℓ₁ - α₁) ⋯ (ℓₘ - αₘ)` of the `m` equations `C`. -/
def product (C : Finset (Equation K n)) : MvPolynomial (Fin n) K := ∏ e ∈ C, e.polynomial

/-- An injection `v` gives each equation `e` a different variable `v e`. It is a matching if each equation involves its variable. -/
def IsMatching (C : Finset (Equation K n)) (v : C ↪ Fin n) : Prop := ∀ e : C, v e ∈ e.val.vars

/-- The product of the `m` different variables `v e` has a nonzero coefficient in the expansion of `product C`. (A term is given by
its vector of exponents.) All the matchings that use these same variables contribute to this coefficient, and they may cancel. -/
def Survives (C : Finset (Equation K n)) (v : C ↪ Fin n) : Prop :=
  (product C).coeff (∑ e, Finsupp.single (v e) 1) ≠ 0

/-! ## Essential covers without equations

This second definition serves only to test the first. -/

/-- A hyperplane is an affine subspace of dimension `n - 1`. (The empty set counts as an affine subspace, so we have to exclude it.) -/
def IsHyperplane (H : AffineSubspace K (Fin n → K)) : Prop := (∃ p, p ∈ H) ∧ Module.finrank K H.direction + 1 = n

/-- The hyperplanes `𝓗` cover the cube, no proper subset of them does, and no coordinate axis is parallel to them all. -/
structure IsEssentialArrangement (𝓗 : Finset (AffineSubspace K (Fin n → K))) : Prop where
  hyperplanes : ∀ H ∈ 𝓗, IsHyperplane H
  covers : cube K n ⊆ ⋃ H ∈ 𝓗, H
  irredundant : ∀ 𝓖 ⊂ 𝓗, ¬ cube K n ⊆ ⋃ H ∈ 𝓖, H
  every_axis : ∀ i, ∃ H ∈ 𝓗, Pi.single i 1 ∉ H.direction

end EssentialCovers
