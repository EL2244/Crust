import OneWayActions.Definitions.ZeroKnowledge
import OneWayActions.Machines.Calculus

/-! # The honest verifier is one of the cheating ones -/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

/-- A zero-knowledge proof has a simulator for the view of its own verifier. -/
theorem Oracle.IsZeroKnowledgeProof.exists_simulator {O : Oracle} {α : Type} [Coded α] {L : Set α} {V : α → Verifier}
    {P : ∀ x, (V x).Prover} (proof : O.IsZeroKnowledgeProof L V P) :
    ∃ (simulator : ∀ x, Law (V x).View) (ε : ℕ → ℝ), O.Draws simulator ∧ Negligible ε ∧
      ∀ x ∈ L, statDist (simulator x) ((V x).view (P x)) ≤ ε (codeLength x) := by
  have input : PTime enc fun p : α × List Bool => p.1 := PTime.self.fst
  obtain ⟨simulator, ε, draws, negligible, close⟩ := proof.zeroKnowledge (fun p => (V p.1).coins) (fun p => (V p.1).ask)
    (proof.sizes.ptime.fst.pull _ input).polyTime (efficient_iff.2 (proof.ask.call input.weaken PTime.var.oTime))
  have sameView (x : α) (i : ℕ) :
      Verifier.viewAfter { V x with accepts := fun _ => true } (P x) i = (V x).viewAfter (P x) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (Law.bind · _) ih
  exact ⟨fun x => simulator (x, []), ε, draws_iff.2 (draws.call (PTime.self.pair .nil)), negligible,
    fun x mem => (congrArg (statDist (simulator (x, []))) (sameView x _)).ge.trans (close x mem [])⟩

end OneWayActions
