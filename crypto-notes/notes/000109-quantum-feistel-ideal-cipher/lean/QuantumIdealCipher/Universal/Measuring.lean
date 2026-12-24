import QuantumIdealCipher.Hybrid.Experiments
import QuantumIdealCipher.Worlds.Measured
import QuantumIdealCipher.Background.MeasuredRuns

/-! # A distinguisher who measures her interfaces

She is the case of an experiment in which the label of a query is its interface. Her chance of accepting does not depend
on the names of the registers. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Finset
open scoped Kronecker
variable {Q Q' Λ M M' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] [Fintype M] [DecidableEq M]
  [Fintype M'] [DecidableEq M']

namespace Experiment
variable (D : QueryAlgorithm Q Bool) {e : Q ≃ Q'} (label : Q' → Λ) {E : Experiment Q Λ M} {E' : Experiment Q' Λ M'}
  {ι : M → M'}

/-- `E'` is `E` with the query register renamed by `e`, and with the memory a part of a larger one that the calls do not
leave. -/
structure Renames (E' : Experiment Q' Λ M') (E : Experiment Q Λ M) (e : Q ≃ Q') (ι : M → M') : Prop where
  injective : ι.Injective
  start : ∀ m, E'.start (ι m) = E.start m
  call : ∀ l, ActsOn (E'.call l) (Prod.map e ι) (E.call l)

theorem Renames.state_eq (h : E'.Renames E e ι) (l : List Λ) (q : Q) (w : D.Work) (m : M) :
    E'.state (renamed D e) label l ((e q, w), ι m) = E.state D (label ∘ e) l ((q, w), m) := by
  induction l generalizing q w m with
  | nil => simp [state, tensor, h.start]
  | cons b l ih =>
    rw [state, state, kronecker_one_mulVec, kronecker_one_mulVec]
    refine (Fintype.sum_equiv (e.prodCongr (.refl _)) _ _ fun ⟨q', w'⟩ => congrArg₂ (· * ·) (by simp) ?_).symm
    simp only [onOuter_slice]
    refine ((h.call l _ (q', m)).trans (congrArg (fun ψ => (E.call l *ᵥ ψ) (q', m)) (funext fun p => ?_))).symm
    exact keep_congr .rfl (ih ..)

/-- Each output is at least as likely in the larger memory, and in both the probabilities add up to one. -/
theorem Renames.acceptance_eq [Fintype Λ] (h : E'.Renames E e ι) (valid : E.IsValid) (valid' : E'.IsValid) :
    E'.acceptance (renamed D e) label = E.acceptance D (label ∘ e) := by
  have le (event : Bool → Prop) :
      ∑ labels : Fin D.queries → Λ,
          outcomeProb (E.state D (label ∘ e) (List.ofFn labels)) (fun z => event (D.output z.1)) ≤
        ∑ labels : Fin D.queries → Λ,
          outcomeProb (E'.state (renamed D e) label (List.ofFn labels)) fun z => event ((renamed D e).output z.1) :=
    sum_le_sum fun labels _ => le_of_eq_of_le (by simp [Prod.map, h.state_eq])
      (outcomeProb_comp_le ((e.injective.prodMap Function.injective_id).prodMap h.injective) _ _)
  have total := valid.sum_normSq_state D (label ∘ e) D.queries
  have total' := valid'.sum_normSq_state (renamed D e) label D.queries
  simp only [← outcomeProb_add_not _ fun z : _ × M => D.output z.1 = true, sum_add_distrib] at total
  simp only [← outcomeProb_add_not _ fun z : _ × M' => (renamed D e).output z.1 = true, sum_add_distrib] at total'
  rw [acceptance, acceptance]
  linarith [le (· = true), le (¬· = true)]

/-- The experiment that answers with `call j` after `j` queries to the first interface. -/
abbrev counting (start : Ket M) (call : ℕ → Op ((Q ⊕ Q') × M)) : Experiment (Q ⊕ Q') Bool M :=
  ⟨start, fun l => call (l.count true)⟩

theorem isValid_counting {S : StatefulOracle (Q ⊕ Q')} (valid : S.IsValid) : (counting S.start S.call).IsValid :=
  ⟨valid.start_isState, fun _ => valid.call_isUnitary _⟩

end Experiment

variable (D : QueryAlgorithm (Q ⊕ Q') Bool)

theorem measuredProb_eq_acceptance (start : Ket M) (call : ℕ → Op ((Q ⊕ Q') × M)) :
    measuredProb D start call = (Experiment.counting start call).acceptance D Sum.isLeft := by
  have states (l) : measuredRun D start call l = (Experiment.counting start call).state D Sum.isLeft l := by
    induction l with
    | nil => rfl
    | cons b l ih => rw [measuredRun, ih, proj_mulVec_eq_keep, Experiment.state, labelled]
  simp only [measuredProb, Experiment.acceptance, states]

theorem measuredAcceptance_eq_acceptance (S : StatefulOracle Q) (O : Op Q') :
    measuredAcceptance D S O = (Experiment.counting S.start (S.beside O).call).acceptance D Sum.isLeft :=
  (measuredAcceptance_eq_measuredProb D S O).trans (measuredProb_eq_acceptance ..)

theorem measuredAcceptance_of_no_queries (S : StatefulOracle Q) (O : Op Q') (state : IsState S.start)
    (none : D.queries = 0) : measuredAcceptance D S O = outcomeProb D.start (D.output · = true) := by
  rw [measuredAcceptance, none]
  simpa [measuredState, state.normSq_eq] using outcomeProb_tensor D.start S.start (D.output · = true) fun _ => True

end QuantumIdealCipher
