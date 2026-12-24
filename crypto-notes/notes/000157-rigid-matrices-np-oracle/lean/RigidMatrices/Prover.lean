import RigidMatrices.Prover.Witnessing
import Shared.Complexity.Circuit.CookLevin

/-!
# The prover is an algorithm

The rest of the project shows statements of the form "`Q` holds, or the prover aborts" (`Prover/OrAborts.lean`), and in
the end it does so for a `Q` that is false. Here such a statement becomes a Turing machine with an NP oracle, so that
neither this form of statement nor our notion of a verifier has to be trusted.

1. `Stored.pIn`: what a verifier checks at polynomial cost is in NP.
2. `Obtains.witness` and `Obtains.largest`: so the oracle finds witnesses, and largest witnesses, by binary search.
3. `OrAborts.finds`: by induction on the derivation, an algorithm lists the hard matrices that the prover meets.
-/

noncomputable section

namespace RigidMatrices

open Complexity

variable {F : Type} [Coded F] [Finite F]

/-- **If `Q` is false, the prover outputs a hard matrix.** On input `1ⁿ` it works with matrices of order `2 ^ ν n`. It
then applies any polynomial-time function `finish` to the input and the matrix. -/
theorem OrAborts.algorithm [Data F] [Word F] {Hard : ℕ → ∀ n, Square n F → Prop} {Q : ℕ → Prop} (h : OrAborts Hard Q)
    (test : Refutable Hard) {ν : ℕ → ℕ} (hν : PolyTime ν) (le : ∀ n, 2 ^ ν n ≤ n + 1)
    (finish : ℕ → (Σ n, Square n F) → Σ n, Square n F)
    (hfinish : PolyTime fun x : ℕ × Σ n, Square n F => finish x.1 x.2) :
    ∃ A : ℕ → Σ n, Square n F,
      (PolyTimeWithNP fun n => finish n (A n)) ∧ ∀ n, ¬ Q (ν n) → Hard (ν n) (A n).1 (A n).2 := by
  -- The oracle is satisfiability.
  obtain ⟨T, mem, hard⟩ : ∃ T ∈ NP, HardFor NP T :=
    ⟨_, completeFor_NP_SAT.1, hardFor_NP_SAT.trans (karpReduces_language _)⟩
  have stored : Stored enc ν := ⟨hν.ptime, (PTime.self.pbound.add (.const 1)).of_le le, .number hν.ptime.btime⟩
  obtain ⟨out, hout, spec⟩ := h.finds hard test stored.obtains
  -- The algorithm takes the first matrix of the list.
  let empty : Σ n, Square n F := ⟨0, fun u => u.elim0⟩
  have output := OTime.apply hout (fun n l => finish n (l.headD empty)) <| hfinish.ptime.pull
    (fun x : Σ _ : ℕ, List _ => (x.1, x.2.headD empty)) (ptree_ext.node (PTime.var.headD (.const empty)))
  have : Nonempty (Σ n, Square n F) := ⟨empty⟩
  have matrices : Recognized (enc : Unit → Tree) fun _ => Σ n, Square n F :=
    .sigma .nat (.matrix (.fin .var) (.fin .var) (.of_listed (.const _)))
  refine ⟨fun n => (out n).headD empty, ⟨T, mem, output.polyTimeWith (hY := matrices)⟩, fun n fails => ?_⟩
  obtain ⟨M, l, eq⟩ := List.exists_cons_of_ne_nil (mt (spec n).2 fails)
  exact (spec n).1 _ (by simp [eq])

end RigidMatrices
