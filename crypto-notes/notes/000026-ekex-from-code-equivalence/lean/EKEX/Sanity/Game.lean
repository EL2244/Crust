import EKEX.Sanity.Leaky
import EKEX.Sessions.Quantum.Gain
import EKEX.Sessions.Classical.Queries

/-! # The game means what it should

There are gate sets, both kinds of Eve accept with a probability, and both can win against a protocol that is insecure. -/

noncomputable section
namespace EKEX
open Complexity Function Matrix Shared.Quantum Watching

/-- All unitaries on at most three qubits form a gate set. -/
theorem exists_gateSet : ∃ G : EKEX.GateSet, G.gates = gatesOn 3 :=
  ⟨⟨gatesOn 3, subset_rfl, (invertibleGates_gatesOn 3).inv_mem, toffoliHadamard_subset_gatesOn hadamard_mem_toffoliHadamard,
    ⟨by norm_num, by rw [oneQubit_diagonal]; exact isUnitary_diagonal fun x => by split_ifs <;> simp⟩,
    fun _ few f => ⟨few, isIsometry_basisMap f.injective⟩⟩, rfl⟩

variable {In : Type} [Bits In] {n : ℕ}

theorem QuantumEve.strategy_is_probability {G : EKEX.GateSet} (E : QuantumEve G In n) (H : Hash) (x : In) (keys : Keys n) :
    0 ≤ E.strategy H x keys ∧ E.strategy H x keys ≤ 1 :=
  let ⟨circuit⟩ := E.compiled
  let ⟨_, _, asks⟩ := E.asks
  ⟨(circuit.ordinary asks).nonneg H x keys, (circuit.ordinary asks).le_one H x keys⟩

theorem ClassicalEve.strategy_is_probability (E : ClassicalEve In n) (H : Hash) (x : In) (keys : Keys n) :
    0 ≤ E.strategy H x keys ∧ E.strategy H x keys ≤ 1 :=
  let ⟨_, _, _, _, _, ordinary, _⟩ := E.listed
  ⟨ordinary.nonneg H x keys, ordinary.le_one H x keys⟩

/-- One query, one request and one gate break the protocol in which Bob sends his bits. -/
theorem classical_eve_breaks_leaky : ∃ eve : ClassicalEve (Fin 1 → Leaky.implementation.Transcript) 1,
    eve.gates = 3073 ∧ Leaky.implementation.advantage eve.strategy = 1 / 2 := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Leaky.Wire
  obtain ⟨input, reads⟩ := Leaky.exists_input
  let hashed : Fin 1088 ↪ Fin N := ⟨fun i => e (.inl (.inr i)), fun _ _ h => by simpa using h⟩
  let answer : Option (Fin 512) ↪ Fin N := ⟨fun i => e (.inr (.inr i)), fun _ _ h => by simpa using h⟩
  refine ⟨⟨N, input ∘ e.symm, [.hash (fun i => e (.inl (.inl i))) hashed, .key 0 (fun i => e (.inr (.inl i))) answer,
    .gate xor (answer (some 0)) (hashed ⟨512, by omega⟩) (answer none)], answer none⟩, rfl,
    Leaky.Compares.advantage fun H t keys x salt tags key shown tested => ?_⟩
  have request (y : Block) (z : Fin N → Bool) (i : Fin 2) : extend hashed y z (e (.inr (.inl i))) = z (e (.inr (.inl i))) :=
    extend_apply' _ _ _ fun ⟨_, h⟩ => Sum.inl_ne_inr (e.injective h)
  have kept (y : Option (Fin 512) → Bool) (z : Fin N → Bool) (i : Fin 1088) : extend answer y z (hashed i) = z (hashed i) :=
    extend_apply' _ _ _ fun ⟨_, h⟩ => Sum.inr_ne_inl (e.injective h)
  simp only [ClassicalEve.strategy, ClassicalStep.run, update_self, answer.injective.extend_apply, kept, hashed.injective.extend_apply,
    comp_def, request, Eve.start, Equiv.symm_apply_apply, reads t x salt tags shown, Sum.elim_inl, Sum.elim_inr, Keys.answer_eq,
    Keys.stored, tested, Option.elim_some, Bool.true_and]
  rfl

/-- The same for a quantum Eve, over any gate set. -/
theorem quantum_eve_breaks_leaky (G : EKEX.GateSet) : ∃ eve : QuantumEve G (Fin 1 → Leaky.implementation.Transcript) 1,
    eve.gates = 3073 ∧ Leaky.implementation.advantage eve.strategy = 1 / 2 := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Leaky.Wire
  obtain ⟨input, reads⟩ := Leaky.exists_input
  let query : Fin 1088 ⊕ Fin 1088 ↪ Fin N := Embedding.inl.trans e.toEmbedding
  let ask : Fin 2 ⊕ Option (Fin 512) ↪ Fin N := Embedding.inr.trans e.toEmbedding
  have apart (i j) : query i ≠ ask j := fun h => Sum.inl_ne_inr (e.injective h)
  let E : QuantumEve G (Fin 1 → Leaky.implementation.Transcript) 1 := ⟨N, input ∘ e.symm, [.hash query, .key 0 ask,
    .gate ⟨.cnot, universal G (reversibleGates_subset cnot_mem_reversibleGates),
      wire₂ _ _ (apart (.inr ⟨512, by omega⟩) (.inr (some 0)))⟩], ask (.inr (some 0))⟩
  refine ⟨E, rfl, Leaky.Compares.advantage fun H t keys x salt tags key shown tested => ?_⟩
  have start (w : Leaky.Wire) : E.start t (e w) = _ :=
    (congrArg (fun w => (input w).elim false (wiresOf t)) (e.symm_apply_apply w)).trans (reads t x salt tags shown w)
  obtain ⟨z, hz⟩ : ∃ z : Fin N → Bool, z = addAnswer query (H (queryInput query (E.start t))) (E.start t) := ⟨_, rfl⟩
  have asking (j) : z (ask j) = Sum.elim (fun _ => true) (fun _ => false) j := by
    rw [hz, addAnswer, overwrite_of_notMem _ _ _ fun ⟨i, h⟩ => apart i j h, Bool.xor_false]
    exact start (.inr j)
  have hashed (i) : z (query (.inr i)) = H (keyInput 0 salt x) i := by
    rw [hz, addAnswer, overwrite_apply, show queryInput query (E.start t) = keyInput 0 salt x from funext fun i => start (.inl (.inl i))]
    exact (congrArg (xor · _) (start (.inl (.inr i)))).trans (Bool.false_xor _)
  have untouched (v) (y : Fin N → Bool) (i) : overwrite ask v y (query i) = y (query i) :=
    overwrite_of_notMem ask v y fun ⟨j, h⟩ => apart i j h.symm
  have request : queryInput ask z = fun _ => true := funext fun i => asking (.inl i)
  have respond (r a) : QuantumStep.respond ask r a (ket z) = if r = fun _ => true then ket (addAnswer ask a z) else 0 := by
    funext y
    by_cases h : y = addAnswer ask a z
    · split_ifs with hr <;> simp [QuantumStep.respond, h, request, ket_apply, hr]
    · have : addAnswer ask a y ≠ z := fun e => h (by simp [← e])
      split_ifs <;> simp [QuantumStep.respond, ket_of_ne h, ket_of_ne this]
  change QuantumStep.run (W := Fin N) H (ask (.inr (some 0))) [.hash query, .key 0 ask, .gate _] keys (ket (E.start t)) = _
  rw [QuantumStep.run, onWires_xorOracle_eq, basisMap_mulVec_ket, ← hz, QuantumStep.run_key,
    Fintype.sum_eq_single (fun _ => true) fun r ne => by simp [respond, ne, QuantumStep.run, outcomeProb],
    respond, ite_eq_left rfl, QuantumStep.run, QuantumStep.run, PlacedGate.op, onWires_cnot, basisMap_mulVec_ket, outcomeProb_ket]
  simp only [wire₂_zero, wire₂_one, update_self, addAnswer, overwrite_apply, asking, hashed, Sum.elim_inr, Bool.false_xor,
    untouched, Bool.xor_false, Keys.answer_eq,
    Keys.stored, tested, Option.elim_some, Bool.true_and]
  rfl

end EKEX
