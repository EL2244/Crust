import AaronsonAmbainis.Sanity.Algorithms
import AaronsonAmbainis.Sanity.ProtocolExamples

/-!
# Queries in superposition

A party can run any quantum query algorithm of the shared library, with the same number of queries and the same distribution
of outputs. If both parties run Deutsch's algorithm, they share the parity of two bits after one query each.
-/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open scoped Kronecker

/-- Every quantum query algorithm is a procedure. -/
theorem Procedure.exists_of_queryAlgorithm {Ω : ProductSpace} {O : QuantumAccess Ω} {Out Out' : Type}
    (A : QueryAlgorithm O.Query Out) (out : Out → Out') :
    ∃ p : Procedure O A.Work Out', p.queries = A.queries ∧
      ∀ H o, (p.run H o (ketbra A.start A.start)).trace.re = A.prob (O.oracle H) (out · = o) := by
  classical
  have steps (t : ℕ) (next : Procedure O A.Work Out') : ∃ p : Procedure O A.Work Out', p.queries = t + next.queries ∧
      ∀ H o, p.run H o (ketbra A.start A.start) =
        next.run H o (ketbra (A.state (O.oracle H) t) (A.state (O.oracle H) t)) := by
    induction t generalizing next with
    | zero => exact ⟨next, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨p, count, run⟩ := ih (.query (.operate ![A.step t] (by simpa using (A.step_isUnitary t).conjTranspose_mul) fun _ => next))
      refine ⟨p, by simp [count, queries, add_assoc], fun H o => ?_⟩
      simp [run, Procedure.run, conjugate, conj_ketbra, A.state_succ]
  let r := (Fintype.equivFin (O.Query × A.Work)).symm
  obtain ⟨p, count, run⟩ := steps A.queries <| .operate (fun e => proj (· = r e))
    (by
      simp only [conjTranspose_proj, proj_mul_proj, and_self]
      exact (Equiv.sum_comp r fun s => proj (· = s)).trans (isPOVM_proj id).sum_eq_one)
    fun e => .result (out (A.output (r e)))
  refine ⟨p, by simp [count, queries], fun H o => ?_⟩
  rw [run, Procedure.run, trace_sum, Complex.re_sum, QueryAlgorithm.prob, outcomeProb_eq, ← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [conjugate, conj_ketbra, Procedure.run, ← outcomeProb_single, outcomeProb_eq_normSq]
  split_ifs
  · rw [trace_ketbra, braket_self, Complex.ofReal_re]
  · simp

/-- In Theorem 10.1(c), Alice's queries have to be classical. Here each party makes one query, the keys never differ, and an
eavesdropper needs two queries on every oracle. -/
theorem Example.exists_quantum_advantage : ∃ P : Protocol (phaseAccess (Fin 2)) (Option Bool) (Option Bool),
    P.QueriesAtMost 1 1 ∧ P.KeysNeverDiffer ∧ ∀ eve, P.KeyIsFoundBy eve → ∀ H, 2 ≤ (eve []).queries H := by
  obtain ⟨A, one, parity⟩ := exists_deutsch
  obtain ⟨p, count, run⟩ := Procedure.exists_of_queryAlgorithm (O := phaseAccess (Fin 2)) A some
  let P : Protocol (phaseAccess (Fin 2)) (Option Bool) (Option Bool) :=
    { WorkA := A.Work, WorkB := A.Work, Message := Unit, startA_isDensity := A.start_isState.isDensity,
      startB_isDensity := A.start_isState.isDensity, conversation := .finish p p, .. }
  have output (H : Fin 2 → Bool) (k : Bool) :
      A.prob (phaseOracle H) (some · = some k) = if k = (H 0 != H 1) then 1 else 0 := by
    have accept := parity H
    have reject := A.prob_not (isUnitary_phaseOracle H) (· = true)
    simp only [QueryAlgorithm.acceptance, Bool.not_eq_true] at accept reject
    cases k <;> cases h0 : H 0 <;> cases h1 : H 1 <;> simp_all
  have prob (H : Fin 2 → Bool) (k j : Bool) :
      P.prob H [] (some k) (some j) = if k = (H 0 != H 1) ∧ j = (H 0 != H 1) then 1 else 0 := by
    rw [Protocol.prob_eq]
    refine (congrArg₂ (· * ·) (run H _) (run H _)).trans ?_
    rw [phaseAccess_oracle, output, output, ite_zero_mul_ite_zero, one_mul]
  refine ⟨P, P.queriesAtMost_of_circuits fun t => ?_, fun H t k j differ => ?_, fun eve finds H => ?_⟩
  · cases t <;> simp [P, Conversation.aliceQueries, Conversation.bobQueries, count, one]
  · cases t
    · exact (prob H k j).trans (ite_eq_right (by grind))
    · exact (Protocol.prob_eq_zero_iff ..).2 (.inl rfl)
  · have key (H : Fin 2 → Bool) : (eve []).eval H = (H 0 != H 1) := finds H [] _ _ (by rw [prob, ite_eq_left ⟨rfl, rfl⟩]; exact one_pos)
    have all : (eve []).queried H = Finset.univ := Finset.eq_univ_of_forall fun i => by
      by_contra unread
      have same := QueryTree.eval_eq_of_mem_leaf (t := eve []) (x := H) (z := Function.update H i (!H i))
        fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj unread) _ _
      rw [key, key] at same
      fin_cases i <;> simp at same
    simpa [all] using (eve []).card_queried_le H

end AaronsonAmbainis
