import Mathlib
import Shared.ProofSystems.CNF
/-!
# Random CNFs

A random `k`-CNF with `n` variables and `m` clauses consists of `m` independent clauses, each uniform among the clauses on `k`
distinct variables.
-/
noncomputable section
namespace ProofSystems.RandomCNF

/-- `k` literals on distinct variables. Every clause arises in the same number of orders. -/
abbrev ProperClause (n k : ℕ) := {c : Fin k → Literal (Fin n) // Function.Injective fun i => (c i).1}

/-- The outcomes of drawing `m` clauses, all equally likely. There are some whenever `k ≤ n`. -/
abbrev Sample (n k m : ℕ) := Fin m → ProperClause n k

def Sample.toCNF {n k m : ℕ} (ω : Sample n k m) : CNF (Fin n) := List.ofFn fun j => List.ofFn (ω j).1

open Classical in
/-- The probability that a random `k`-CNF with `n` variables and `m` clauses has the property `P`. If `k > n` and `m > 0`, there is
nothing to draw and it is 0 for every `P`. -/
def prob (n k m : ℕ) (P : CNF (Fin n) → Prop) : ℝ :=
  ((Finset.univ.filter fun ω : Sample n k m => P ω.toCNF).card : ℝ) / Fintype.card (Sample n k m)

end ProofSystems.RandomCNF
