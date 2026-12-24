import OneWayToHiding.Circuits.Ancillas
import Shared.Quantum.Circuits.Parallel

/-! # The gates of Grover's search

Proposition 12.6 counts only queries. So here we only show that its other steps are products of gates on three qubits, and make
no attempt to keep the products short. -/

noncomputable section
namespace OneWayToHiding.Grover
open Matrix Shared.Quantum Function
variable {Q X W : Type} [Fintype Q] [DecidableEq Q]

/-- `U` is a product of gates. -/
abbrev OfGates (U : Op (Q → Bool)) : Prop := U ∈ Submonoid.closure {V : Op (Q → Bool) | IsGate V}

theorem ofGates_gate {U : Op (Q → Bool)} (h : IsGate U) : OfGates U := Submonoid.subset_closure h

theorem OfGates.exists_circuit {U : Op (Q → Bool)} (h : OfGates U) (a b : ℕ) :
    ∃ C : Circuit a b Q, C.queries = 0 ∧ ∀ O side, C.op O side = U := by
  induction h using Submonoid.closure_induction with
  | mem _ h => exact ⟨[.gate h.choose], rfl, fun _ _ => (one_mul _).trans h.choose_spec⟩
  | one => exact ⟨[], rfl, fun _ _ => rfl⟩
  | mul _ _ _ _ second first =>
    obtain ⟨C, none, op⟩ := first
    obtain ⟨C', none', op'⟩ := second
    exact ⟨C ++ C', by simp [none, none'], by simp [Circuit.op_append, op, op']⟩

/-- With one spare qubit `s`, in any state, we can flip `t` under any condition on the others. -/
theorem ofGates_flipIf (controls : List Q) {t s : Q} {f : (Q → Bool) → Bool} (ne : t ≠ s) (ht : t ∉ controls) (hs : s ∉ controls)
    (reads : ∀ z z', (∀ q ∈ controls, z q = z' q) → f z = f z') : OfGates (basisMap (flipIf t f)) := by
  induction controls generalizing t s f with
  | nil => exact ofGates_gate (isGate_flipIf [] (by simp) ht reads)
  | cons q L ih =>
    rw [List.mem_cons, not_or] at ht hs
    obtain ⟨F, readsL, rfl⟩ : ∃ F : Bool → (Q → Bool) → Bool,
        (∀ v z z', (∀ q ∈ L, z q = z' q) → F v z = F v z') ∧ f = fun z => F (z q) z :=
      ⟨fun v z => f (update z q v), fun v z z' h => reads _ _ fun r hr => by
        by_cases e : r = q
        · simp [e]
        · simpa [e] using h r ((List.mem_cons.1 hr).resolve_left e), by simp⟩
    have blind {r} (hr : r ∉ L) (v z c) : F v (update z r c) = F v z :=
      readsL _ _ _ fun q hq => update_of_ne (fun e : q = r => hr (e ▸ hq)) _ _
    have base := ih ne ht.2 hs.2 (readsL false)
    have change := ih (f := fun z => xor (F false z) (F true z)) ne.symm hs.2 ht.2 fun z z' h => by simp only [readsL _ z z' h]
    have toffoli := ofGates_gate (isGate_flipIf (t := t) (f := fun z => z q && z s) [q, s] le_rfl (by simp [ht.1, ne])
      fun z z' h => by simp only [h q (by simp), h s (by simp)])
    have all := mul_mem base (mul_mem change (mul_mem toffoli (mul_mem change toffoli)))
    simp only [basisMap_mul_basisMap] at all
    refine (congrArg (OfGates ∘ basisMap) (funext fun z => funext fun r => ?_)).mp all
    simp only [Function.comp_apply, flipIf, blind ht.2, blind hs.2]
    simp only [update_apply, ne, ne.symm, Ne.symm ht.1, Ne.symm hs.1, ite_true, ite_false]
    by_cases rt : r = t
    · simp only [rt, ite_true]
      cases z q <;> cases z t <;> cases z s <;> cases F false z <;> cases F true z <;> rfl
    · by_cases rs : r = s
      · simp only [rs, ne.symm, ite_true, ite_false]
        cases z s <;> cases F false z <;> cases F true z <;> rfl
      · simp only [rt, rs, ite_false]

/-- Add a function of the qubits `X` to the qubits `W`. This is what `xorOracle code` does to the basis. -/
def addCode (code : (X → Bool) → W → Bool) (z : X ⊕ W → Bool) : X ⊕ W → Bool :=
  Sum.elim (z ∘ Sum.inl) fun r => xor (z (.inr r)) (code (z ∘ Sum.inl) r)

theorem addCode_elim (code : (X → Bool) → W → Bool) (x c) :
    addCode code (Sum.elim x c) = Sum.elim x fun r => xor (c r) (code x r) := rfl

theorem addCode_involutive (code : (X → Bool) → W → Bool) : Involutive (addCode code) := fun z => by
  ext (q | r) <;> simp [addCode]

variable [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

theorem ofGates_addCode [Nontrivial W] (code : (X → Bool) → W → Bool) : OfGates (basisMap (addCode code)) := by
  suffices h : ∀ T : Finset W, OfGates (basisMap (addCode fun x r => r ∈ T && code x r)) by simpa using h .univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    rw [show addCode (fun x r => r ∈ (∅ : Finset W) && code x r) = id by ext z (q | r) <;> simp [addCode], basisMap_id]
    exact one_mem _
  | insert t T ht ih =>
    obtain ⟨s, ne⟩ := exists_ne t
    have one := ofGates_flipIf (Finset.univ.toList.map Sum.inl) (t := .inr t) (s := .inr s) (f := fun z => code (z ∘ Sum.inl) t)
      (by simpa using ne.symm) (by simp) (by simp) fun z z' h => congrArg (code · t) (funext fun q => h _ (by simp))
    have all := mul_mem one ih
    rw [basisMap_mul_basisMap] at all
    refine (congrArg (OfGates ∘ basisMap) ?_).mp all
    ext z (q | r)
    · simp [addCode, flipIf, update_apply]
    · by_cases e : r = t <;> simp [addCode, flipIf, update_apply, e, ht]

theorem ofGates_signs [Nontrivial W] (f : (X → Bool) → Bool) :
    OfGates (onWires (Embedding.inl : X ↪ X ⊕ W) (diagonal fun x => if f x then -1 else 1)) := by
  obtain ⟨t, -⟩ := exists_pair_ne W
  have half := mul_mem (ofGates_gate (isGate_signFlip (.inr t))) (ofGates_addCode fun x (_ : W) => f x)
  refine (congrArg OfGates (ext_ket fun y => ext_elim fun x c => ?_)).mp (mul_mem half half)
  generalize ket y = ψ
  simp only [← mulVec_mulVec, basisMap_mulVec_of_involutive (addCode_involutive _), onWires_diagonal, signFlip, mulVec_diagonal,
    Function.comp_apply, addCode_elim, Sum.elim_inr, show Sum.elim x c ∘ (Embedding.inl : X ↪ X ⊕ W) = x from rfl]
  by_cases hf : f x = true <;> by_cases hc : c t = true <;> simp [hf, hc]

theorem ofGates_hadamardTransform : OfGates (onWires (Embedding.inl : X ↪ X ⊕ W) (hadamardTransform X)) := by
  suffices h : ∀ T : Finset X,
      OfGates (onWires (Embedding.inl : X ↪ X ⊕ W) (qubitwise fun q => if q ∈ T then QGate.hadamard.matrix else 1)) by
    simpa [hadamardTransform] using h .univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [OfGates, qubitwise_one]
  | insert t T ht ih =>
    have gate : IsGate (onWires (Embedding.inl : X ↪ X ⊕ W) (onWires (wire₁ t) QGate.hadamard.matrix)) :=
      ⟨⟨_, toffoliHadamard_subset_gatesOn hadamard_mem_toffoliHadamard, (wire₁ t).trans .inl⟩, (onWires_onWires ..).symm⟩
    have all := mul_mem (ofGates_gate gate) ih
    rw [← onWires_mul, onWires_wire₁, qubitwise_mul] at all
    refine (congrArg (fun U => OfGates (onWires _ (qubitwise U))) (funext fun q => ?_)).mp all
    by_cases e : q = t <;> simp [e, ht]

end OneWayToHiding.Grover
