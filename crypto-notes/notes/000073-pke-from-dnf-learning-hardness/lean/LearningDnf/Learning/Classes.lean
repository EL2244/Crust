import LearningDnf.Background.Basic

/-! # Formulas and juntas over the field with two elements

The proofs add and multiply bits, so they take them from `F2`. `Learning/Translation.lean` shows that the classes of the
statements become the classes below. -/

namespace LearningDnf
open Pke

variable {N : ℕ}

/-- A class of functions of N bits. -/
abbrev Class (N : ℕ) : Type := (V N → F2) → Prop

/-- A term is a list of literals. The literal (i, b) says that variable i has the value b. -/
abbrev Term (N : ℕ) : Type := List (Fin N × F2)

def Holds (T : Term N) (x : V N) : Prop := ∀ l ∈ T, x l.1 = l.2

/-- f is the OR of the terms in the list F. -/
def IsOr (F : List (Term N)) (f : V N → F2) : Prop := ∀ x, f x = 1 ↔ ∃ T ∈ F, Holds T x

/-- f is an OR of at most N terms. -/
def IsDnf (N : ℕ) : Class N := fun f => ∃ F, F.length ≤ N ∧ IsOr F f

/-- f is an OR of at most N terms, each with at most K literals. -/
def IsNarrowDnf (K N : ℕ) : Class N := fun f => ∃ F, F.length ≤ N ∧ (∀ T ∈ F, T.length ≤ K) ∧ IsOr F f

/-- f applies a predicate to the bits at K positions. -/
def IsJunta (K N : ℕ) : Class N := fun f =>
  ∃ (P : V K → F2) (position : Fin K → Fin N), ∀ x, f x = P fun k => x (position k)

end LearningDnf
