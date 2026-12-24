import NikeParties.Statements
import Shared.Probability.Basic

/-!
# Three parties with pairwise secrets (Sections 2 and 4)

Imagine a Carol who shares her real secret with Alice and a made-up one with Eve's Bob. She can be completed to a run
with the real secret of Alice and Bob, or with the made-up one. If both runs end in agreement, then Alice and Eve's Bob
both output Carol's key. The general form of this argument is in `Attack/MadeUp`.
-/

namespace NikeParties

theorem triangle : Triangle := by
  intro W K AB AC BC alice bob carol secrets
  let agree (ac bc ab : W) := alice ab ac = bob ab bc ∧ alice ab ac = carol ac bc
  calc _ = ((AC.prod BC).ex fun hers => AB.pr (agree hers.1 hers.2)) ^ 2 := congrArg (· ^ 2) (Law.pr_prod' ..)
    _ ≤ (AC.prod BC).ex fun hers => AB.pr (agree hers.1 hers.2) ^ 2 := Law.ex_sq_le ..
    _ ≤ (AC.prod BC).ex fun hers => (AB.prod AB).pr fun ab => bob ab.2 hers.2 = alice ab.1 hers.1 :=
      Law.ex_mono _ fun hers => by
        rw [sq, ← Law.pr_prod_and]
        exact Law.pr_mono _ fun ab ⟨real, madeUp⟩ => madeUp.1.symm.trans (madeUp.2.trans real.2.symm)
    _ = AB.ex fun ab => AC.ex fun ac => AB.ex fun ab' => BC.pr fun bc' => bob ab' bc' = alice ab ac := by
      simp only [Law.pr, Law.ex_prod, AC.ex_comm AB, BC.ex_comm AB]
    _ = _ := by simp only [secrets, Law.pr_prod, Law.ex_prod, Law.ex_const]

end NikeParties
