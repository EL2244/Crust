import Mathlib
import Shared.ProofSystems.CNF
/-!
# The CNFs of Lean's standard library

Lean's SAT checker has the same literals and clauses, keeps the clauses in an array, and evaluates to `Bool`. The two
notions of truth agree.
-/
namespace ProofSystems
variable {V : Type} {C : Clause V} {Φ : CNF V} {x : V → Bool}

theorem Clause.holds_iff_eval : C.Holds x ↔ Std.Sat.CNF.Clause.eval x C = true := by
  simp only [Clause.Holds, Std.Sat.CNF.Clause.eval, List.any_eq_true, beq_iff_eq]

theorem CNF.holds_iff_sat : Φ.Holds x ↔ Std.Sat.CNF.Sat x ⟨Φ.toArray⟩ := by
  simp only [CNF.Holds, Clause.holds_iff_eval, Std.Sat.CNF.Sat, Std.Sat.CNF.eval, List.all_toArray, List.all_eq_true]

theorem CNF.not_satisfiable_iff_unsat : ¬Φ.Satisfiable ↔ Std.Sat.CNF.Unsat ⟨Φ.toArray⟩ := by
  simp only [CNF.Satisfiable, CNF.holds_iff_sat, Std.Sat.CNF.Sat, Std.Sat.CNF.Unsat, not_exists, Bool.not_eq_true]

end ProofSystems
