import Superquadratic.Definitions.ExtendedFrege
/-!
# Extended Frege is sound

This checks the definition: the extension rule cannot be used to prove anything but tautologies.
-/
namespace Superquadratic
open ProofSystems.Frege
variable {F : System} {goal : Formula ℕ} {lines : List (Formula ℕ)}

/-- Every assignment to the variables of the goal extends to one that satisfies all the lines. -/
theorem ExtendedProof.tautology (h : ExtendedProof F goal lines) : goal.Tautology := by
  intro x
  suffices ∃ y, goal.eval y = goal.eval x ∧ ∀ B ∈ lines, B.eval y = true from
    let ⟨y, same, holds⟩ := this; same ▸ holds goal h.2
  replace h := h.1
  induction h with
  | nil => exact ⟨x, by simp⟩
  | infer _ infers earlier ih =>
    obtain ⟨y, same, holds⟩ := ih
    refine ⟨y, same, List.forall_mem_cons.2 ⟨?_, holds⟩⟩
    cases infers with
    | hypothesis h => exact h.elim
    | @rule r σ =>
      exact (Formula.eval_subst ..).trans (r.sound _ fun B hB =>
        (Formula.eval_subst ..).symm.trans (holds _ (earlier (List.mem_map_of_mem hB))))
  | @name earlier v A _ fresh ih =>
    obtain ⟨y, same, holds⟩ := ih
    have unchanged B (hB : B ∈ goal :: A :: earlier) : B.eval (Function.update y v (A.eval y)) = B.eval y :=
      Formula.eval_congr fun v' hv' => Function.update_of_ne (ne_of_mem_of_not_mem hv' (fresh B hB)) ..
    refine ⟨_, (unchanged goal (by simp)).trans same, List.forall_mem_cons.2 ⟨?_, fun B hB => ?_⟩⟩
    · simp [iff, Formula.eval, unchanged A (by simp)]
    · exact (unchanged B (by simp [hB])).trans (holds B hB)

end Superquadratic
