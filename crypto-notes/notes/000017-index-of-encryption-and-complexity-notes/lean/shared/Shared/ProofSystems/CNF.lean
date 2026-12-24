/-!
# Literals, clauses and CNFs

The variables range over any type `V`, and an assignment is a function `V → Bool`.
-/
namespace ProofSystems
variable {V : Type}

/-- The literal `(v, b)` says that the variable `v` has the value `b`. -/
abbrev Literal (V : Type) := V × Bool

/-- A disjunction of literals. Its width is its length. -/
abbrev Clause (V : Type) := List (Literal V)

/-- A conjunction of clauses. -/
abbrev CNF (V : Type) := List (Clause V)

/-- Some literal of the clause is true at `x`. -/
def Clause.Holds (C : Clause V) (x : V → Bool) : Prop := ∃ l ∈ C, x l.1 = l.2

/-- Every clause is true at `x`. -/
def CNF.Holds (Φ : CNF V) (x : V → Bool) : Prop := ∀ C ∈ Φ, C.Holds x

def CNF.Satisfiable (Φ : CNF V) : Prop := ∃ x, Φ.Holds x

/-- `Φ` is a `k`-CNF: no clause has more than `k` literals. -/
def CNF.WidthAtMost (Φ : CNF V) (k : Nat) : Prop := ∀ C ∈ Φ, C.length ≤ k

/-- The number of occurrences of literals, so an empty clause costs nothing. The number of clauses is `Φ.length`. -/
def CNF.size (Φ : CNF V) : Nat := (Φ.map List.length).sum

end ProofSystems
