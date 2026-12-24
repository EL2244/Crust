import Mathlib

/-!
# Constraint satisfaction problems, and the algorithm

The definitions of Section 1 of the paper. The domain is a type D and the variables form a type V.
-/

namespace TractableCSP
open Finset

/-! ## Languages and instances -/

/-- A constraint language: finitely many relations on the domain D. -/
structure ConstraintLanguage (D : Type) where
  size : ℕ
  arity : Fin size → ℕ
  rel : ∀ i, Set (Fin (arity i) → D)

variable {D V : Type} {ℓ : ℕ}

/-- A constraint names a relation of the language and a tuple of variables, which may repeat. -/
abbrev Constraint (Γ : ConstraintLanguage D) (V : Type) := Σ i : Fin Γ.size, Fin (Γ.arity i) → V

/-- An instance is a list of constraints. -/
abbrev Instance (Γ : ConstraintLanguage D) (V : Type) := List (Constraint Γ V)

variable {Γ : ConstraintLanguage D}

def HasSolution (I : Instance Γ V) : Prop :=
  ∃ s : V → D, ∀ c ∈ I, (fun j => s (c.2 j)) ∈ Γ.rel c.1

/-! ## Tractable languages -/

/-- Applied coordinatewise to any ℓ tuples of a relation, w returns a tuple of that relation. -/
def IsPolymorphism (Γ : ConstraintLanguage D) (w : (Fin ℓ → D) → D) : Prop :=
  ∀ i (t : Fin ℓ → Fin (Γ.arity i) → D), (∀ m, t m ∈ Γ.rel i) → (fun j => w fun m => t m j) ∈ Γ.rel i

/-- A Taylor operation (Definition 1.1). For every position it satisfies an identity in x and y that has x there on the
left and y on the right. A side of an identity is given by the positions that hold x. -/
def IsTaylor (w : (Fin ℓ → D) → D) : Prop :=
  2 ≤ ℓ ∧ ∀ i, ∃ left right : Fin ℓ → Bool, left i = true ∧ right i = false ∧
    ∀ x y, w (fun j => if left j then x else y) = w (fun j => if right j then x else y)

/-- As in the paper, *tractable* means that there is a Taylor polymorphism. -/
def Tractable (Γ : ConstraintLanguage D) : Prop :=
  ∃ (ℓ : ℕ) (w : (Fin ℓ → D) → D), IsPolymorphism Γ w ∧ IsTaylor w

/-! ## Partial solutions and the linear system -/

/-- An assignment to some of the variables. The paper's family of sets Z_T is one set of these. -/
abbrev Partial (V D : Type) := V → Option D

variable [Fintype V] [DecidableEq V] [Fintype D]

/-- The variables that y assigns. -/
def vars (y : Partial V D) : Finset V := {v | (y v).isSome}

/-- The assignment y ∪ {v ↦ a}. -/
def assign (y : Partial V D) (v : V) (a : D) : Partial V D := Function.update y v (some a)

/-- The restriction of y to the variables in U. -/
def restrict (y : Partial V D) (U : Finset V) : Partial V D := fun v => if v ∈ U then y v else none

/-- The assignments to at most k variables that satisfy every constraint all of whose variables they assign. -/
def partialSolutions (k : ℕ) (I : Instance Γ V) : Set (Partial V D) :=
  {y | #(vars y) ≤ k ∧ ∀ c ∈ I, ∀ t, (∀ j, y (c.2 j) = some (t j)) → t ∈ Γ.rel c.1}

/-- The numbers μ solve the linear system that tests z against the family Z. -/
structure SolvesSystem {Λ : Type} [CommRing Λ] (k : ℕ) (Z : Set (Partial V D)) (z : Partial V D)
    (μ : Partial V D → Λ) : Prop where
  /-- (1.1): the numbers fit together. -/
  marginal : ∀ y v, #(vars y) < k → y v = none → ∑ a, μ (assign y v a) = μ y
  /-- (1.2): they vanish outside Z. -/
  support : ∀ y, #(vars y) ≤ k → y ∉ Z → μ y = 0
  /-- (1.3): they fix z. -/
  fixes : μ z = 1 ∧ ∀ y, vars y = vars z → y ≠ z → μ y = 0

/-- The linear system is solvable over the ring Λ. -/
def Extendable (Λ : Type) [CommRing Λ] (k : ℕ) (Z : Set (Partial V D)) (z : Partial V D) : Prop :=
  ∃ μ : Partial V D → Λ, SolvesSystem k Z z μ

/-! ## The algorithms -/

/-- One round of deletions keeps the members of Z that pass the test against Z. -/
def prune {α : Type} (test : Set α → α → Prop) (Z : Set α) : Set α := {z ∈ Z | test Z z}

/-- If the rounds are repeated until one of them deletes nothing, then something is left. -/
def SomethingSurvives {α : Type} (start : Set α) (test : Set α → α → Prop) : Prop :=
  ∃ rounds, let Z := (prune test)^[rounds] start; prune test Z = Z ∧ Z.Nonempty

/-- **Algorithm 1** accepts, at the level k and with the primes up to d. -/
def Accepts (k d : ℕ) (I : Instance Γ V) : Prop :=
  SomethingSurvives (partialSolutions k I) fun Z z => ∀ p, p.Prime → p ≤ d → Extendable (ZMod p) k Z z

/-- Neither rule of the k-consistency algorithm deletes z. -/
def Consistent (k : ℕ) (Z : Set (Partial V D)) (z : Partial V D) : Prop :=
  (∀ U, restrict z U ∈ Z) ∧ (#(vars z) < k → ∀ v, z v = none → ∃ a, assign z v a ∈ Z)

/-- **Cohomological k-consistency** accepts (Section 11). -/
def CohomologicalAccepts (k : ℕ) (I : Instance Γ V) : Prop :=
  SomethingSurvives (partialSolutions k I) fun Z z => Consistent k Z z ∧ Extendable ℤ k Z z

end TractableCSP
