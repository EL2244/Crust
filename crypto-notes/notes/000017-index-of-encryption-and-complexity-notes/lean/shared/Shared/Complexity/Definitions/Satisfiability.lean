import Shared.Complexity.Definitions.Netlist
import Shared.ProofSystems.CNF

/-! # Satisfiability problems -/

noncomputable section

namespace Complexity

open ProofSystems

/-- The satisfiable formulas in conjunctive normal form. The names of the variables are written in unary. -/
def SAT : Set (CNF ℕ) := {Φ | Φ.Satisfiable}

/-- Those with at most `k` literals in each clause. -/
def kSAT (k : ℕ) : Set (CNF ℕ) := {Φ | Φ.WidthAtMost k ∧ Φ.Satisfiable}

/-- The circuits with one output that accept some input. -/
def CircuitSAT : Set (Σ n, Netlist (Fin n) Unit) := {C | ∃ x, C.2.run x () = 1}

end Complexity
