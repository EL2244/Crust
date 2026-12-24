import Shared.Probability.Definitions
import Shared.ProofSystems.RandomCNF.Basic
/-!
# A random CNF as a probability distribution

`prob` and `clauseProb` are probabilities under uniform laws, so the general theory, such as the Chernoff bound, applies to
them. The instance that they ask for comes from `nonempty_properClause`.
-/
noncomputable section
namespace ProofSystems.RandomCNF
open Finset
variable {n k m : ℕ}

/-- The law of a random `k`-CNF with `n` variables and `m` clauses. -/
def distribution (n k m : ℕ) (hk : k ≤ n) : Law (CNF (Fin n)) :=
  have := nonempty_properClause hk
  law fun ω : Sample n k m => ω.toCNF

open Classical in
private theorem fraction_eq_pr {Ω : Type} [inst : Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    ((univ.filter E).card : ℝ) / Fintype.card Ω = (unif Ω).pr E := by
  have same : Fintype.ofFinite Ω = inst := Subsingleton.elim _ _
  simp only [Law.pr, unif, unifOn, Law.ofFinset]
  rw [same, ← mul_sum, sum_boole, card_univ, inv_mul_eq_div]

theorem prob_eq_pr_unif [Nonempty (ProperClause n k)] (P : CNF (Fin n) → Prop) :
    prob n k m P = (unif (Sample n k m)).pr fun ω => P ω.toCNF := fraction_eq_pr _

theorem clauseProb_eq_pr_unif [Nonempty (ProperClause n k)] (A : Clause (Fin n) → Prop) :
    clauseProb n k A = (unif (ProperClause n k)).pr fun c => A (List.ofFn c.1) := fraction_eq_pr _

theorem pr_distribution (hk : k ≤ n) (P : CNF (Fin n) → Prop) : (distribution n k m hk).pr P = prob n k m P :=
  have := nonempty_properClause hk
  (prob_eq_pr_unif P).symm

end ProofSystems.RandomCNF
