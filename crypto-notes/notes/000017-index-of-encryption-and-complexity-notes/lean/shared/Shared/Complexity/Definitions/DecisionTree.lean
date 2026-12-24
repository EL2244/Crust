/-!
# Decision trees, DNFs and restrictions

This file uses only core Lean.
-/

namespace Complexity

variable {ι β : Type}

/-- A tree that reads bits indexed by `ι` and has results in `β` at its leaves. -/
inductive DecisionTree (ι β : Type)
  | leaf (b : β)
  | query (i : ι) (next : Bool → DecisionTree ι β)

namespace DecisionTree

def eval : DecisionTree ι β → (ι → Bool) → β
  | leaf b, _ => b
  | query i next, x => (next (x i)).eval x

/-- The largest number of queries on a path. -/
def depth : DecisionTree ι β → Nat
  | leaf _ => 0
  | query _ next => max (next false).depth (next true).depth + 1

/-- The number of leaves. -/
def size : DecisionTree ι β → Nat
  | leaf _ => 1
  | query _ next => (next false).size + (next true).size

end DecisionTree

/-- A decision tree of depth at most `d` computes `f`. -/
def HasDecisionTree (f : (ι → Bool) → β) (d : Nat) : Prop := ∃ T : DecisionTree ι β, T.depth ≤ d ∧ T.eval = f

/-- An OR of terms. A term is an AND of literals, and the literal `(i, b)` says that the variable `i` has the value `b`. -/
abbrev DNF (ι : Type) := List (List (ι × Bool))

def DNF.eval (F : DNF ι) (x : ι → Bool) : Bool := F.any fun T => T.all fun l => x l.1 == l.2

/-- No term has more than `w` literals. -/
def DNF.WidthAtMost (F : DNF ι) (w : Nat) : Prop := ∀ T ∈ F, T.length ≤ w

/-- A restriction fixes some variables and leaves the others free (`none`). -/
abbrev Restriction (ι : Type) := ι → Option Bool

/-- The input that agrees with `ρ` on the fixed variables and with `x` on the free ones. -/
def Restriction.fill (ρ : Restriction ι) (x : ι → Bool) : ι → Bool := fun i => (ρ i).getD (x i)

end Complexity
