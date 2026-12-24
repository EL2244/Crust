import Shared.Complexity.PolyTime.Calculus.Finset
import Shared.Complexity.PolyTime.Calculus.Pull
import Shared.Complexity.PolyTime.Tactic

/-!
# Algorithms that pay for their subroutines

The paper describes each part of the algorithm as a polynomial amount of work together with calls to subroutines, and
then counts the calls. Here every call has a price, and `Computes O e price f` says that `f` can be computed in
polynomial time with calls whose prices add up to at most `price`. As in the calculus of polynomial time, the input `a`
is given by a code `e a`. A larger allowance of time, such as `n ^ log n`, is granted by padding that code.

Prices are a device of the proof. With the oracle that answers nothing, `Computes` is polynomial time on a Turing
machine.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity

/-- An oracle answers certain questions, each at a price. -/
structure Oracle where
  allowed : Set Tree
  answer : Tree → Tree
  price : Tree → ℕ

/-- The oracle that answers nothing. -/
def Oracle.silent : Oracle := ⟨∅, id, fun _ => 0⟩

/-- The questions asked so far, with their answers. -/
def Oracle.table (O : Oracle) (asked : List Tree) : List (Tree × Tree) := asked.map fun q => (q, O.answer q)

/-- Whatever has been asked, `attempt` either gives the result or names a new question. All the questions that it can
name together cost at most `price`. -/
def Oracle.Leads {β : Type} (O : Oracle) (price : ℕ) (attempt : List Tree → Tree ⊕ β) (result : β) : Prop :=
  ∃ needed : Finset Tree, (∀ q ∈ needed, q ∈ O.allowed) ∧ ∑ q ∈ needed, O.price q ≤ price ∧
    ∀ asked, attempt asked = .inr result ∨ ∃ q ∈ needed, q ∉ asked ∧ attempt asked = .inl q

/-- `O'` answers everything that `O` does, at the same price, once the question is marked with a tag. -/
def Oracle.Extends (O' O : Oracle) : Prop :=
  ∀ q, (q ∈ O.allowed → .node .nil q ∈ O'.allowed) ∧ O'.answer (.node .nil q) = O.answer q ∧
    O'.price (.node .nil q) = O.price q

variable {α : Type} {β : α → Type} [∀ a, Coded (β a)]

/-- The code of an input together with a table of answers. -/
def withTable (O : α → Oracle) (e : α → Tree) (p : α × List Tree) : Tree := .node (e p.1) (enc ((O p.1).table p.2))

/-- `f a` can be computed in polynomial time, with questions to `O a` that cost at most `price a` in all. -/
def Computes (O : α → Oracle) (e : α → Tree) (price : α → ℕ) (f : ∀ a, β a) : Prop :=
  ∃ attempt : ∀ a, List Tree → Tree ⊕ β a,
    PTime (withTable O e) (fun p => attempt p.1 p.2) ∧ ∀ a, (O a).Leads (price a) (attempt a) (f a)

/-- Something with the property `P a` can be computed at this price. -/
def Finds (O : α → Oracle) (e : α → Tree) (price : α → ℕ) (P : ∀ a, β a → Prop) : Prop :=
  ∃ f : ∀ a, β a, Computes O e price f ∧ ∀ a, P a (f a)

/-- The inputs `a`, each with a further value `b` that has the property `P a`. For `p` of this type, `p.1.1` is `a`,
`p.1.2` is `b`, and `p.2` is the proof. -/
abbrev With {β : α → Type} (P : ∀ a, β a → Prop) : Type := {p : Σ a, β a // P p.1 p.2}

end GraphIsomorphism
