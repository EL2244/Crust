import UnconditionalEncryption.Statements.Channels
import Superlinear.Quantum.Dilation

/-!
# A circuit of channels is a circuit of as many unitaries

A circuit of channels applies one of several Kraus operators `K e` and forgets which. A circuit of unitaries does the same if it
writes `e` on fresh qubits, the environment, and never touches them again. For one channel this is Stinespring's dilation,
`exists_unitary_dilation` of the companion note 000139.
-/

noncomputable section
namespace UnconditionalEncryption
open Function Matrix Shared.Quantum
open Superlinear (IsChannelOn inputDensity)
open Superlinear.Quantum (HasGates hasGates_onWires onQubits_mixture exists_unitary_dilation)

variable {ι κ ε ε' ρ Ω η : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε]
  [Fintype ε'] [DecidableEq ε'] [Fintype Ω] [DecidableEq Ω] [Fintype η] {k s t : ℕ}

/-! ## Unitaries that record a Kraus operator -/

/-- A circuit of `s` unitaries on `k` qubits takes `|ψ⟩ |0⟩` to `∑ K e |ψ⟩ |e⟩`. -/
def Dilates (k : ℕ) (K : (ε → Bool) → Op (ι → Bool)) (s : ℕ) : Prop :=
  ∃ U, HasGates k U s ∧ ∀ ψ z, (U *ᵥ sideBySide ψ zeros) z = (K (z ∘ .inr) *ᵥ ψ) (z ∘ .inl)

namespace Dilates
variable {K : (ε → Bool) → Op (ι → Bool)}

/-- The circuit can be placed on any qubits `main` and `env` of a register. The state may be entangled with the `rest`. -/
theorem place (h : Dilates k K s) (main : ι → Ω) (env : ε → Ω) (rest : ρ → Ω)
    (distinct : Injective (Sum.elim (Sum.elim main env) rest)) :
    ∃ V, HasGates k V s ∧ ∀ ψ : (ρ → Bool) → Ket (ι → Bool),
      (V *ᵥ fun z => ψ (z ∘ rest) (z ∘ main) * zeros (z ∘ env)) = fun z => (K (z ∘ env) *ᵥ ψ (z ∘ rest)) (z ∘ main) := by
  obtain ⟨U, gates, acts⟩ := h
  let w : ι ⊕ ε ↪ Ω := ⟨Sum.elim main env, distinct.comp Sum.inl_injective⟩
  have apart (i r) : w i ≠ rest r := distinct.ne (Sum.inl_ne_inr (a := i) (b := r))
  refine ⟨_, gates.embed w, fun ψ => funext fun z => ?_⟩
  refine ((onWires_mulVec ..).trans (congrArg (fun φ => (U *ᵥ φ) (z ∘ w)) (funext fun v => ?_))).trans (acts (ψ (z ∘ rest)) (z ∘ w))
  change sideBySide (ψ (overwrite w v z ∘ rest)) zeros (overwrite w v z ∘ w) = _
  rw [overwrite_comp, overwrite_comp_of_disjoint w v z apart]

theorem one : Dilates k (fun _ : Empty → Bool => (1 : Op (ι → Bool))) 0 :=
  ⟨1, .one, fun ψ z => by rw [one_mulVec, one_mulVec, sideBySide, zeros, ket_apply, ite_eq_left (funext fun i => i.elim), mul_one]⟩

/-- One circuit after another, each with its own environment. -/
theorem mul {K' : (ε' → Bool) → Op (ι → Bool)} (h' : Dilates k K' t) (h : Dilates k K s) :
    Dilates k (fun e : ε ⊕ ε' → Bool => K' (e ∘ .inr) * K (e ∘ .inl)) (s + t) := by
  obtain ⟨U, gates, first⟩ := h.place (Ω := ι ⊕ ε ⊕ ε') .inl (.inr ∘ .inl) (.inr ∘ .inr) (by simp [Injective])
  obtain ⟨U', gates', second⟩ := h'.place (Ω := ι ⊕ ε ⊕ ε') .inl (.inr ∘ .inr) (.inr ∘ .inl) (by simp [Injective])
  refine ⟨_, gates'.mul gates, fun ψ z => ?_⟩
  have fresh : (zeros : Ket (ε ⊕ ε' → Bool)) = sideBySide zeros zeros := by
    rw [zeros, zeros, zeros, sideBySide_ket]
    exact congrArg _ (funext fun i => by cases i <;> rfl)
  have halfway : U *ᵥ sideBySide ψ zeros = fun z => (K (z ∘ .inr ∘ .inl) *ᵥ ψ) (z ∘ .inl) * zeros (z ∘ .inr ∘ .inr) := by
    refine ((congrArg _ (funext fun z => ?_)).trans (first fun r => zeros r • ψ)).trans (funext fun z => ?_)
    · rw [fresh]
      exact (mul_assoc _ _ _).symm.trans (mul_rotate _ _ _).symm
    · rw [mulVec_smul]
      exact mul_comm _ _
  rw [← mulVec_mulVec, halfway, second fun r => K r *ᵥ ψ, ← mulVec_mulVec]
  rfl

/-- The same circuit on some of the qubits. -/
theorem onWires (h : Dilates k K s) (w : ι ↪ κ) : Dilates k (fun e => onWires w (K e)) s := by
  obtain ⟨U, gates, acts⟩ := h
  let wires : ι ⊕ ε ↪ κ ⊕ ε := w.sumMap (.refl ε)
  refine ⟨_, gates.embed wires, fun ψ z => ?_⟩
  have writes (v) : overwrite wires v z = Sum.elim (overwrite w (v ∘ .inl) (z ∘ .inl)) (v ∘ .inr) := by
    refine ((eq_overwrite_iff ..).2 ⟨?_, funext ?_⟩).symm
    · rintro (i | i) outside
      exacts [overwrite_of_notMem w _ _ fun ⟨j, same⟩ => outside ⟨.inl j, congrArg Sum.inl same⟩, (outside ⟨.inr i, rfl⟩).elim]
    · rintro (i | i)
      exacts [overwrite_apply w _ _ i, rfl]
  simp only [onWires_mulVec, writes]
  exact acts (fun v => ψ (overwrite w v (z ∘ .inl))) (z ∘ wires)

end Dilates

/-! ## Mixed states as mixtures of vectors -/

/-- The mixed state that is `ψ j` with probability `‖ψ j‖²`. -/
def mixture {X : Type} (ψ : η → Ket X) : Op X := ∑ j, ketbra (ψ j) (ψ j)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem inputDensity_mixture (x : ι → Bool) (ψ : η → Ket (κ → Bool)) :
    inputDensity x (mixture ψ) = mixture fun j => inputState x (ψ j) := by
  ext y z
  simp only [inputDensity, mixture, inputState, ketbra_def, ket_def, of_apply, Matrix.sum_apply]
  split_ifs <;> simp

theorem proj_mixture (E : (ι → Bool) → Prop) (ψ : η → Ket (ι → Bool)) :
    proj E * mixture ψ * proj E = mixture fun j => proj E *ᵥ ψ j := by
  simp only [mixture, Matrix.mul_sum, Matrix.sum_mul, ← conj_ketbra, conjTranspose_proj]

theorem expectation_mixture (E : (ι → Bool) → Prop) (ψ : η → Ket (ι → Bool)) :
    expectation (proj E) (mixture ψ) = ∑ j, outcomeProb (ψ j) E := by
  simp only [mixture, expectation_sum_right, expectation_proj_ketbra]

/-! ## Circuits of channels -/

/-- **The dilation of a circuit.** Each channel on `k` qubits becomes one unitary on `3 k` qubits. -/
theorem ChannelCircuit.exists_dilation (C : ChannelCircuit k ι) :
    ∃ (ε : Type) (_ : Fintype ε) (_ : DecidableEq ε) (K : (ε → Bool) → Op (ι → Bool)), Dilates (3 * k) K C.length ∧
      ∀ (η : Type) [Fintype η] (ψ : η → Ket (ι → Bool)), C.run (mixture ψ) = mixture fun j : η × _ => K j.2 *ᵥ ψ j.1 := by
  induction C with
  | nil => exact ⟨Empty, inferInstance, inferInstance, _, .one, fun η _ ψ => by simp [run, mixture, Fintype.sum_prod_type]⟩
  | cons gate C ih =>
    obtain ⟨ε, _, _, K', later, runs⟩ := ih
    obtain ⟨_, m, few, w, Φ, channel, rfl⟩ := gate
    obtain ⟨K, U, rfl, unitary, blocks⟩ := exists_unitary_dilation channel
    have first : Dilates (3 * k) K 1 := by
      refine ⟨_, hasGates_onWires (.refl _) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) unitary, fun ψ z => ?_⟩
      rw [onWires_refl]
      refine (Shared.Quantum.sum_sumElim _).trans (Finset.sum_congr rfl fun u _ => ?_)
      rw [Fintype.sum_eq_single (fun _ => false) fun e other => by simp [sideBySide, zeros, ket_def, other]]
      simp [sideBySide, zeros, ket_def, ← blocks]
    refine ⟨_, inferInstance, inferInstance, _, Nat.add_comm 1 C.length ▸ later.mul (first.onWires w), fun η _ ψ => ?_⟩
    have step := (onQubits_mixture w K ψ).trans (Fintype.sum_prod_type' _).symm
    refine ((congrArg (run C) step).trans (runs _ fun j : η × _ => onWires w (K j.2) *ᵥ ψ j.1)).trans ?_
    simp only [mixture, Fintype.sum_prod_type, ← mulVec_mulVec]
    exact Finset.sum_congr rfl fun j _ => (Shared.Quantum.sum_sumElim (κ := ε) fun e =>
      ketbra (K' (e ∘ .inr) *ᵥ onWires w (K (e ∘ .inl)) *ᵥ ψ j) (K' (e ∘ .inr) *ᵥ onWires w (K (e ∘ .inl)) *ᵥ ψ j)).symm

/-- Qubits that are not measured turn a vector into a mixture. -/
theorem outcomeProb_place [Fintype ρ] [DecidableEq ρ] {main : ι → Ω} {env : ε → Ω} {rest : ρ → Ω}
    (partition : Bijective (Sum.elim (Sum.elim main env) rest)) (ψ : (ρ → Bool) → (ε → Bool) → Ket (ι → Bool))
    (E : (ι → Bool) → Prop) :
    outcomeProb (fun z : Ω → Bool => ψ (z ∘ rest) (z ∘ env) (z ∘ main)) (fun z => E (z ∘ main)) =
      ∑ r, ∑ e, outcomeProb (ψ r e) E := by
  classical
  simp only [outcomeProb_eq]
  refine (((Equiv.ofBijective _ partition).symm.arrowCongr (.refl Bool)).sum_comp fun z =>
    if E (z ∘ .inl ∘ .inl) then ‖ψ (z ∘ .inr) (z ∘ .inl ∘ .inr) (z ∘ .inl ∘ .inl)‖ ^ 2 else 0).trans ?_
  rw [Shared.Quantum.sum_sumElim, Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => (Shared.Quantum.sum_sumElim _).trans Finset.sum_comm

end UnconditionalEncryption
