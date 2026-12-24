import CircuitFiles.Inputs
import LedgerRules.SubstitutionCount
/-! The count of substitutions in the test that rows follow from op lists. -/
namespace StepInputs.StepBounds
open CompiledCircuits _root_.StepBounds
theorem twins_solved (E : Array Rq) {σ} (h : Solved σ) : Solved (E.foldl twin (σ, {})).1 :=
  Array.foldl_induction (fun _ (s : Sg × Std.HashMap _ _) => Solved s.1) h fun _ _ x => by unfold twin; dsimp only; split; exacts [elim_solved x _, x]
/-- On every table that follows builds, any larger count gives the same result. -/
theorem twin_count (F E D : Array Rq) {n} (x) : let σ := (D.foldl twin (E.foldl elim (F.foldl elim {}), {})).1; σ.size ≤ n → red σ n x = red σ σ.size x ∧ (red σ n x).any (σ.contains ·.1) = false := fun l =>
  have s := red_size (twins_solved D (elims_solved E (elims_solved F empty_solved))) x; have e := red_settled _ _ _ x s l; ⟨e, e ▸ s⟩
#print axioms twin_count
end StepInputs.StepBounds
