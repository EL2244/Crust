import EKEX.Sessions.Quantum.Watcher
import EKEX.Sessions.Quantum.Deferred
import EKEX.Quantum.Eve
import Shared.Quantum.Circuits.Oracles

/-! # A detection is the output of a circuit

The circuit ends by asking whether any of the further qubits is 1. -/

noncomputable section
namespace EKEX.Watching
open Complexity Function Matrix Shared.Quantum
variable {G : EKEX.GateSet} {a s : ℕ} {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

theorem Program.implementable {U : Hash → (Block → ℝ) → Op (R → Bool)} {q g : ℕ} (h : Program G a U q g) :
    OracleImplementable (Q := fun _ : Unit => Fin 1088 ⊕ Fin 1088) G.gates (fun (H : Hash) _ => xorOracle H) (U · 1) (g + q) q a := by
  induction h with
  | gates h => exact .const h
  | query w => exact (OracleImplementable.query () w).congr fun H => (dampedQuery_one w H).symm
  | andThen _ _ before after => exact (after.mul before).mono (by omega) (by omega) (by omega)

theorem gates_eq {W : Type} (C : HashCircuit G W) : C.gates = C.length + 1023 * QOracleCircuit.queries C := by
  unfold HashCircuit.gates
  induction C with
  | nil => rfl
  | cons s C ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    cases s
    · simp only [QOracleCircuit.queries_gate]; omega
    · simp only [QOracleCircuit.queries_query]; omega

theorem Encodes.tests {A : Hash → Op (I ⊕ R → Bool)} (h : Encodes G a A s) :
    ∃ g q : ℕ, g + q ≤ s + Fintype.card R + a + 2 ^ 14 * (Fintype.card I + 1) ∧
      Tests G (fun H (x : I → Bool) => (coin (detection (A H) (ket (Sum.elim x fun _ => false)))).map fun b (_ : Unit) => b) g q := by
  classical
  obtain ⟨K, _, _, U, q, g, hU, cost, same⟩ := h
  let raised (z : (I ⊕ R) ⊕ K → Bool) (_ : Unit) : Bool := decide (∃ k, z (.inr k) = true)
  have any : HasCirc raised (Fintype.card K) := ((IsProj.pi fun _ : Unit => IsProj.id (α := Bool)).comp_circ
    (HasCirc.decideExists (f := fun (k : K) (z : (I ⊕ R) ⊕ K → Bool) => z (.inr k)) (s := 0)
      fun k => (IsProj.apply _).hasCirc)).mono (by omega)
  obtain ⟨C, length, queries, implements⟩ :=
    (OracleImplementable.const (implementable_xorOracle (universal G) any)).mul (hU.implementable.onWires Embedding.inl)
  refine ⟨HashCircuit.gates (G := G) C + 2 ^ 12 * (Fintype.card I + 2), _, ?_,
    (tests_quantum (G := G) C ⟨fun i : I => .inl (.inl (.inl (.inl i))), fun _ _ e => by simpa using e⟩
      (fun u : Unit => .inl (.inr u)) fun H x E => ?_).mono (by simp only [Fintype.card_unit]; push_cast; linarith) le_rfl⟩
  · simp only [gates_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at length ⊢
    omega
  let Φ := U H 1 *ᵥ ket (Sum.elim (Sum.elim x fun _ => false) fun _ => false)
  have state : IsState Φ := (hU.isUnitary H).isState_mulVec (isState_ket _)
  have quiet : outcomeProb Φ (fun z => ¬∃ k, z (.inr k) = true) = normSq (A H *ᵥ ket (Sum.elim x fun _ => false)) := by
    rw [outcomeProb_eq, sum_sumElim]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single (fun _ => false) fun b ne => ite_eq_right (not_not.2 (by simpa [funext_iff] using ne)),
      ite_eq_left (by simp), ← same]
    simp only [Φ, mulVec_ket, corner, of_apply]
  have loud : detection (A H) (ket (Sum.elim x fun _ => false)) = outcomeProb Φ fun z => ∃ k, z (.inr k) = true := by
    rw [detection, ← quiet, state.outcomeProb_not, normSq_ket, sub_sub_cancel]
  have start (w : I ↪ (((I ⊕ R) ⊕ K) ⊕ Unit) ⊕ Fin (max (Fintype.card K) a)) (hw : ∀ i, w i = .inl (.inl (.inl (.inl i)))) :
      ket (extend w x fun _ => false) =
        sideBySide (sideBySide (ket (Sum.elim (Sum.elim x fun _ => false) fun _ => false)) zeros) zeros := by
    simp only [zeros, sideBySide_ket]
    refine congrArg ket ((eq_overwrite_iff ..).2 ⟨?_, funext fun i => by rw [Function.comp_apply, hw]; rfl⟩).symm
    rintro ((((i | _) | _) | _) | _) h
    exacts [(h ⟨i, hw i⟩).elim, rfl, rfl, rfl, rfl]
  rw [HashCircuit.final, start _ fun _ => rfl, (implements H).mulVec_eq]
  refine Eq.trans ?_ (outcomeProb_sideBySide_left _ isState_zeros fun z : ((I ⊕ R) ⊕ K) ⊕ Unit → Bool => E (z ∘ Sum.inr)).symm
  beta_reduce
  rw [← mulVec_mulVec, onWires_inl_sideBySide, xorOracle_fresh, outcomeProb_dependent Φ fun z => ket (raised z), loud,
    Law.pr_map, Law.pr_eq, ex_coin (outcomeProb_nonneg _ _) (state.outcomeProb_le_one _), ← state.outcomeProb_not,
    outcomeProb_eq Φ, outcomeProb_eq Φ, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [outcomeProb_ket]
  by_cases up : ∃ k, z (.inr k) = true
  · have : raised z = fun _ => true := funext fun _ => decide_eq_true up
    rw [ite_eq_left up, ite_eq_right (not_not.2 up), this]
    by_cases e : E fun _ => true <;> simp [e]
  · have : raised z = fun _ => false := funext fun _ => decide_eq_false up
    rw [ite_eq_right up, ite_eq_left up, this]
    by_cases e : E fun _ => false <;> simp [e]

end EKEX.Watching
