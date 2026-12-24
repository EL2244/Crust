import OneWayToHiding.Circuits.Layers

/-! # Her qubits beside the extractor's ancillas

How each instruction acts on `withAncilla ψ c`, in which her qubits hold the vector `ψ` and the ancillas the basis state `c`. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q W κ : Type}

/-- One of her operations, as an instruction of the extractor. -/
abbrev Instruction.hers (o : Operation a b Q) : Instruction a b (Q ⊕ W) := .apply (o.map Embedding.inl)

/-- The input register of one of her queries. -/
def inputRegister (w : Fin a ⊕ κ ↪ Q) : Fin a → Q ⊕ W := fun i => .inl (w (.inl i))

/-- The wires of a test of that register, with the result in the ancilla `t`. -/
def testWires (w : Fin a ⊕ κ ↪ Q) (t : W) : Fin a ⊕ Unit ↪ Q ⊕ W :=
  ⟨Sum.map (fun i => w (.inl i)) fun _ => t, by rintro (i | i) (j | j) <;> simp⟩

theorem Instruction.access_eq_hers {m' : Access (Q ⊕ W)} {o : Operation a b Q} (h : .apply (.access m') = Instruction.hers o) :
    ∃ m, o = .access m ∧ m.map Embedding.inl = m' := by
  cases o <;> cases h
  exact ⟨_, rfl, rfl⟩

variable [Fintype W]

def withAncilla (ψ : Ket (Q → Bool)) (c : W → Bool) : Ket (Q ⊕ W → Bool) := sideBySide ψ (ket c)

variable (ψ φ : Ket (Q → Bool)) (c : W → Bool)

theorem withAncilla_elim (z : Q → Bool) (c' : W → Bool) : withAncilla ψ c (Sum.elim z c') = if c' = c then ψ z else 0 := by
  simp [withAncilla, sideBySide, ket_apply]

omit [Fintype W] in
theorem ext_elim {Ψ Φ : Ket (Q ⊕ W → Bool)} (h : ∀ z c, Ψ (Sum.elim z c) = Φ (Sum.elim z c)) : Ψ = Φ :=
  funext fun y => by simpa using h (y ∘ Sum.inl) (y ∘ Sum.inr)

theorem withAncilla_add : withAncilla (ψ + φ) c = withAncilla ψ c + withAncilla φ c := funext fun _ => add_mul ..
theorem withAncilla_sub : withAncilla (ψ - φ) c = withAncilla ψ c - withAncilla φ c := funext fun _ => sub_mul ..
theorem withAncilla_smul (r : ℂ) : withAncilla (r • ψ) c = r • withAncilla ψ c := funext fun _ => mul_assoc ..
@[simp] theorem withAncilla_zero : withAncilla (0 : Ket (Q → Bool)) c = 0 := funext fun _ => zero_mul _

variable [Fintype Q] [DecidableEq Q] [DecidableEq W] (O side : Oracle a b) (S : Set (Bits a))

theorem outcomeProb_withAncilla (E : (Q ⊕ W → Bool) → Prop) :
    outcomeProb (withAncilla ψ c) E = outcomeProb ψ fun z => E (Sum.elim z c) := by
  rw [outcomeProb, sum_sumElim]
  refine Finset.sum_congr rfl fun z _ => (Finset.sum_eq_single c (fun c' _ h => ?_) (by simp)).trans ?_
  · simp [withAncilla_elim, h]
  · simp [withAncilla_elim]

theorem normSq_withAncilla : normSq (withAncilla ψ c) = normSq ψ := by simp [withAncilla, normSq_sideBySide]

theorem proj_withAncilla (E : (Q ⊕ W → Bool) → Prop) :
    proj E *ᵥ withAncilla ψ c = withAncilla (proj (fun z => E (Sum.elim z c)) *ᵥ ψ) c := ext_elim fun z c' => by
  classical
  rw [proj_mulVec, withAncilla_elim, withAncilla_elim, proj_mulVec]
  by_cases h : c' = c <;> simp [h]

/-- The outcome 0 of measuring an ancilla. -/
theorem measure_withAncilla (t : W) :
    proj (fun z : Q ⊕ W → Bool => z (.inr t) = false) *ᵥ withAncilla ψ c = if c t then 0 else withAncilla ψ c := by
  rw [proj_withAncilla]
  cases h : c t <;> simp [proj, h]

theorem hers_withAncilla (o : Operation a b Q) :
    (Instruction.hers o).op O side S *ᵥ withAncilla ψ c = withAncilla (o.op O side *ᵥ ψ) c := by
  rw [Instruction.op, Operation.op_map]; exact onWires_inl_sideBySide ..

/-- Flipping an ancilla under a condition that does not read it. -/
theorem flipIf_withAncilla (t : W) {f : (Q ⊕ W → Bool) → Bool} (reads : ∀ z v, f (update z (.inr t) v) = f z) :
    basisMap (flipIf (.inr t) f) *ᵥ withAncilla ψ c =
      withAncilla (proj (fun z => ¬f (Sum.elim z c)) *ᵥ ψ) c +
        withAncilla (proj (fun z => f (Sum.elim z c)) *ᵥ ψ) (update c t (!c t)) := ext_elim fun z c' => by
  have same (c : W → Bool) (v) : f (Sum.elim z (update c t v)) = f (Sum.elim z c) := by rw [← Sum.update_elim_inr, reads]
  have flip := flipIf_involutive (t := t) (f := fun c => f (Sum.elim z c)) same
  have : update c' t (xor (c' t) (f (Sum.elim z c'))) = c ↔ c' = update c t (xor (c t) (f (Sum.elim z c))) := flip.eq_iff
  simp only [basisMap_mulVec_of_involutive (flipIf_involutive reads), Function.comp_apply, flipIf, Sum.update_elim_inr,
    Pi.add_apply, withAncilla_elim, proj_mulVec, Sum.elim_inr, this]
  cases f (Sum.elim z c) <;> simp

open Classical in
theorem op_test (w : Fin a ⊕ κ ↪ Q) (t : W) :
    (Instruction.test (testWires w t)).op O side S = basisMap (flipIf (.inr t) fun z => input w (z ∘ Sum.inl) ∈ S) := by
  refine (onWires_xorOracle_eq ..).trans (congrArg _ (funext fun z => funext fun q => ?_))
  by_cases h : q = .inr t
  · rw [h, flipIf, update_self]; exact answer_output (testWires w t) _ z ()
  · rw [flipIf, update_of_ne h]; exact answer_of_ne _ _ _ fun _ => Ne.symm h

/-- A test splits her state in two. -/
theorem test_withAncilla (w : Fin a ⊕ κ ↪ Q) (t : W) :
    (Instruction.test (testWires w t)).op O side S *ᵥ withAncilla ψ c =
      withAncilla (proj (input w · ∉ S) *ᵥ ψ) c + withAncilla (proj (input w · ∈ S) *ᵥ ψ) (update c t (!c t)) := by
  classical
  rw [op_test, flipIf_withAncilla ψ c t fun z v => by simp [comp_def]]
  congr 4 <;> ext z
  exacts [decide_eq_true_iff.not, decide_eq_true_iff]

/-- An operator on one ancilla that is chosen by other ancillas, and is `M` in the present state. -/
theorem onQubit_withAncilla (t : W) {U : (Q ⊕ W → Bool) → Op Bool} {M : Op Bool}
    (h : ∀ z v, U (Sum.elim z (update c t v)) = M) :
    onQubit (.inr t) U *ᵥ withAncilla ψ c = ∑ v, M v (c t) • withAncilla ψ (update c t v) := ext_elim fun z c' => by
  simp only [onQubit_mulVec, Sum.update_elim_inr, Finset.sum_apply, Pi.smul_apply, withAncilla_elim, Sum.elim_inr]
  by_cases near : ∃ v, c' = update c t v
  · obtain ⟨v, rfl⟩ := near
    simp only [h, update_self, update_idem, update_eq_self_iff, (update_injective c t).eq_iff]
    cases v <;> cases c t <;> simp
  · have far (v) : update c' t v ≠ c := fun e => near ⟨c' t, by simp [← e]⟩
    simp [far, not_exists.1 near]

end OneWayToHiding
