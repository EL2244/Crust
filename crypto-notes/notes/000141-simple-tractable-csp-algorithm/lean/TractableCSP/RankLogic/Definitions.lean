import TractableCSP.Definitions

/-!
# Fixed-point logic with rank operators

A fragment of the logic of Dawar, Grohe, Holm and Laubner: first-order logic with inflationary fixed points, in which one
can say that two definable matrices of zeros and ones have the same rank modulo a prime. Their logic also has number
variables and arithmetic. Leaving these out only makes it harder for a problem to be definable.

Vocabularies and structures are Mathlib's. A structure has no order on its elements, and a formula uses only its relations.
The formulas are our own, because fixed points and ranks nest with the connectives and quantifiers.
-/

namespace TractableCSP

/-- Symbols with their arities. We reserve the word "language" for constraint languages. -/
abbrev Vocabulary := FirstOrder.Language.{0, 0}

/-- A single symbol, of arity n, for the relation that a fixed point builds. -/
inductive NewSymbol (n : ℕ) : ℕ → Type
  | new : NewSymbol n n

/-- The vocabulary with a new relation symbol of arity n. -/
abbrev Vocabulary.add (σ : Vocabulary) (n : ℕ) : Vocabulary := σ.sum ⟨fun _ => Empty, NewSymbol n⟩

/-- The expansion of the structure M in which the new symbol stands for S. -/
abbrev expand {σ : Vocabulary} {V : Type} {n : ℕ} (M : σ.Structure V) (S : Set (Fin n → V)) : (σ.add n).Structure V :=
  @FirstOrder.Language.sumStructure _ _ V M { RelMap | .new, x => x ∈ S }

/-- The formulas over σ whose free variables lie in X. A binder adds its variables to X. -/
inductive Formula : Vocabulary → Type → Type 1
  | rel {σ X n} (R : σ.Relations n) (x : Fin n → X) : Formula σ X
  | eq {σ X} (x y : X) : Formula σ X
  | not {σ X} (φ : Formula σ X) : Formula σ X
  | and {σ X} (φ ψ : Formula σ X) : Formula σ X
  | ex {σ X} (φ : Formula σ (Option X)) : Formula σ X
  /-- The tuple x lies in the inflationary fixed point of φ. -/
  | ifp {σ X} (n : ℕ) (φ : Formula (σ.add n) (X ⊕ Fin n)) (x : Fin n → X) : Formula σ X
  /-- The matrices of φ and ψ, with m-tuples as rows and n-tuples as columns, have the same rank modulo p. -/
  | sameRank {σ X} (p : ℕ) (prime : p.Prime) (m n : ℕ) (φ ψ : Formula σ (X ⊕ Fin m ⊕ Fin n)) : Formula σ X

open Classical in
/-- The formula holds in the finite structure M when its free variables have the values a. -/
def Formula.Holds {V : Type} [Fintype V] {σ : Vocabulary} {X : Type} : Formula σ X → σ.Structure V → (X → V) → Prop
  | rel R x, M, a => M.RelMap R (a ∘ x)
  | eq x y, _, a => a x = a y
  | not φ, M, a => ¬ φ.Holds M a
  | and φ ψ, M, a => φ.Holds M a ∧ ψ.Holds M a
  | ex φ, M, a => ∃ v, φ.Holds M (Option.elim · v a)
  | ifp n φ x, M, a =>
    let grow (S : Set (Fin n → V)) := S ∪ {y | φ.Holds (expand M S) (Sum.elim a y)}
    ∃ stage, a ∘ x ∈ grow^[stage] ∅
  | sameRank p _ m n φ ψ, M, a =>
    let rank (entry : (X ⊕ Fin m ⊕ Fin n → V) → Prop) : ℕ :=
      Matrix.rank (Matrix.of fun row column => if entry (Sum.elim a (Sum.elim row column)) then (1 : ZMod p) else 0)
    rank (φ.Holds M) = rank (ψ.Holds M)

variable {D V : Type}

/-- A constraint language has one symbol for each of its relations, with the arity of that relation. -/
inductive ConstraintLanguage.Symbol (Γ : ConstraintLanguage D) : ℕ → Type
  | mk (i : Fin Γ.size) : Symbol Γ (Γ.arity i)

/-- Its vocabulary has these relation symbols, and no function symbols. -/
abbrev ConstraintLanguage.vocabulary (Γ : ConstraintLanguage D) : Vocabulary := ⟨fun _ => Empty, Γ.Symbol⟩

/-- An instance as a structure on its variables: a symbol holds of the tuples on which its relation is imposed. -/
abbrev structureOf {Γ : ConstraintLanguage D} (I : Instance Γ V) : Γ.vocabulary.Structure V where
  RelMap | .mk i, x => ⟨i, x⟩ ∈ I

end TractableCSP
