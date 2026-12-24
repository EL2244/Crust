import Shared.Quantum.Interactive.Runs
import Shared.Quantum.Circuits.Measuring

/-! # A chosen-ciphertext attacker can run any quantum eavesdropper

The attacker offers the messages 0 and 1, asks no queries, and runs the eavesdropper's circuit, with its advice, on the public key
and the challenge. So `PostQuantumCCA` implies that encryptions of 0 and 1 look alike to quantum circuits. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity Cryptography Interactive

variable {G : Set QGate} {advice : Advice} {p c S : ℕ} {SK : Type}

theorem Interactive.writeBits_eq_onWires {X : Type} [Bits X] {n : ℕ} (w : Idx X ↪ Fin n) (x : X) :
    writeBits w x = onWires w (basisMap fun v j => xor (v j) (toBools x j)) := by
  rw [writeBits_eq, onWires_basisMap]
  refine congrArg basisMap (funext fun z => (eq_overwrite_iff ..).2 ⟨fun i hi => ?_, funext fun j => ?_⟩)
  · rw [placeBits_of_notMem w x hi, Bool.xor_false]
  · exact congrArg (xor _) (placeBits_apply w x j)

theorem exists_eavesdropping_attacker (hG : toffoliHadamard ⊆ G) {D : Str p × Str c → Law F2} (hD : HasQCirc G advice D S) :
    ∃ A : CCAAttacker G p c, A.size ≤ S + 3 ∧ advice.Allows A.start ∧
      ∀ b pk enc dec, A.play b pk enc dec = (enc b).ex fun y => (D (pk, y)).pr (· = 1) := by
  let I := Idx (Str p × Str c)
  let _ : DecidableEq I := Classical.decEq _
  obtain ⟨g, ⟨⟨a, C, output⟩, σ, size, allowed, computes⟩, agrees⟩ := hD
  -- There are two qubits for the messages, and then the inputs and ancillas of the circuit C.
  have e : F2 ⊕ I ⊕ Fin a ≃ Fin (2 + (p + c + a)) := Fintype.equivFinOfCardEq (by simp [I, card_idx, ZMod.card])
  let state (m : F2 → Bool) (χ : Ket (I ⊕ Fin a → Bool)) : Ket (Fin (2 + (p + c + a)) → Bool) :=
    fun z => sideBySide (ket m) χ (z ∘ e)
  let messages : F2 ↪ Fin _ := Embedding.inl.trans e.toEmbedding
  let main : I ⊕ Fin a ↪ Fin _ := Embedding.inr.trans e.toEmbedding
  let keyBits : Idx (Str p) ↪ I := Embedding.inl
  let challengeBits : Idx (Str c) ↪ I := Embedding.inr
  have onMessages (f m χ) : onWires messages (basisMap f) *ᵥ state m χ = state (f m) χ := by
    simp only [messages, state, ← onWires_onWires, onWires_equiv_mulVec, onWires_inl_sideBySide, basisMap_mulVec_ket]
  have onMain (U m χ) : onWires main U *ᵥ state m χ = state m (U *ᵥ χ) := by
    simp only [main, state, ← onWires_onWires, onWires_equiv_mulVec, onWires_inr_sideBySide]
  have write {X : Type} [Bits X] (w : Idx X ↪ I) (x : X) (m v) (blank : ∀ j, v (w j) = false) :
      writeBits ((w.trans Embedding.inl).trans main) x *ᵥ state m (inputState v σ) =
        state m (inputState (overwrite w (toBools x) v) σ) := by
    rw [writeBits_eq_onWires, ← onWires_onWires, onMain, ← onWires_onWires, inputState_eq, onWires_inl_sideBySide,
      onWires_basisMap, basisMap_mulVec_ket]
    simp only [Function.comp_apply, blank, Bool.false_xor, inputState_eq]
  have support {m χ z} (hz : state m χ z ≠ 0) : z ∘ messages = m ∧ χ (z ∘ main) ≠ 0 :=
    ⟨by_contra fun ne => left_ne_zero_of_mul hz (ket_of_ne ne), right_ne_zero_of_mul hz⟩
  let flip : PlacedGate G F2 := ⟨.not, hG (reversibleGates_subset not_mem_reversibleGates), wire₁ 1⟩
  let A : CCAAttacker G p c :=
    { qubits := 2 + (p + c + a)
      start := state (fun _ => false) (inputState (fun _ => false) σ)
      key := (keyBits.trans Embedding.inl).trans main
      choose := [.gate (flip.relabel messages)]
      messages
      challenge := (challengeBits.trans Embedding.inl).trans main
      guess := (C.relabel main).map .gate
      output := main (output ())
      disjoint := fun i j h => Sum.inl_ne_inr (Sum.inl.inj (main.injective h))
      blank := fun z hz =>
        have blank : (z ∘ main) ∘ Sum.inl = fun _ => false :=
          by_contra fun ne => left_ne_zero_of_mul (support hz).2 (ket_of_ne ne)
        ⟨fun i => congrFun blank (keyBits i), fun j => congrFun blank (challengeBits j)⟩ }
  refine ⟨A, ?_, ?_, fun b pk enc dec => ?_⟩
  · simp only [CircuitAlgorithm.size] at size
    simp only [CCAAttacker.size, A, List.length_map, QCircuit.length_relabel, List.length_singleton]
    omega
  · cases advice
    · obtain rfl : σ = zeros := allowed
      refine funext fun z => Eq.trans ?_ (zeros_comp_equiv e z)
      exact congrFun ((congrArg _ sideBySide_zeros).trans sideBySide_zeros) _
    · exact (normSq_comp_equiv _ (renameBits e)).trans ((isState_ket _).sideBySide ((isState_ket _).sideBySide allowed))
  let offered : F2 → Bool := update (fun _ => false) 1 true
  let seen : I → Bool := Sum.elim (toBools pk) fun _ => false
  have first : (flip.relabel messages).op *ᵥ writeBits A.key pk *ᵥ A.start = state offered (inputState seen σ) := by
    rw [PlacedGate.op_relabel, show flip.op = _ from onWires_not (wire₁ 1)]
    exact (congrArg _ (write keyBits pk _ _ fun _ => rfl)).trans ((onMessages ..).trans
      (congrArg (fun v => state offered (inputState v σ)) (overwrite_inl (toBools pk) _)))
  have second (y : Str c) :
      A.secondStage y (rejecting y dec) (state offered (inputState seen σ)) = (D (pk, y)).pr (· = 1) := by
    have both : overwrite challengeBits (toBools y) seen = toBools (pk, y) :=
      (overwrite_inr (toBools y) seen).trans (funext fun | .inl _ => rfl | .inr _ => rfl)
    have written : writeBits A.challenge y *ᵥ state offered (inputState seen σ) =
        state offered (inputState (toBools (pk, y)) σ) :=
      (write challengeBits y _ _ fun _ => rfl).trans (congrArg (fun v => state offered (inputState v σ)) both)
    refine (runSteps_gates _ (C.relabel main) _ _).trans ?_
    rw [written, QCircuit.op_relabel, onMain]
    refine (outcomeProb_comp_equiv _ (fun z => z (.inr (output ())) = true) (renameBits e)).trans
      ((outcomeProb_sideBySide_right (isState_ket offered) _ fun z => z (output ()) = true).trans ?_)
    refine (computes (toBools (pk, y)) fun v => v () = true).symm.trans ?_
    rw [agrees, Law.pr_map]
    exact Law.pr_congr _ fun _ => decide_eq_true_iff
  have certain (z) (hz : state offered (inputState seen σ) z ≠ 0) : readBits messages z = fun b => b :=
    readBits_eq_iff.2 fun b => (congrFun (support hz).1 b).trans (by by_cases h : b = 1 <;> simp [offered, h])
  have zero (y : Str c) : A.secondStage y (rejecting y dec) 0 = 0 := by
    rw [CCAAttacker.secondStage, mulVec_zero]
    exact runSteps_zero _ _ (by simp [outcomeProb])
  calc A.play b pk enc dec
      = measureBits messages (state offered (inputState seen σ)) fun m ψ =>
          (enc (m b)).ex fun y => A.secondStage y (rejecting y dec) ψ := by rw [← first]; rfl
    _ = _ := (measureBits_of_certain certain fun _ => (Law.ex_congr _ zero).trans (Law.ex_const _ _)).trans (Law.ex_congr _ second)

/-- **Security against chosen ciphertexts includes security against quantum eavesdroppers.** -/
theorem PostQuantumCCA.qIndist_view {E : Encryption (Str p) SK F2 (Str c)} {T : ℕ} {ε : ℝ}
    (secure : PostQuantumCCA G advice E T ε) (hG : toffoliHadamard ⊆ G) (le : S + 3 ≤ T) :
    QIndist G advice S ε (E.view fun _ => 0) (E.view fun _ => 1) := fun D hD => by
  obtain ⟨A, size, allowed, plays⟩ := exists_eavesdropping_attacker hG hD
  have bound := secure A (size.trans le) allowed
  simp only [CCAAttacker.accepts, plays] at bound
  exact bound

end Shared.Quantum
