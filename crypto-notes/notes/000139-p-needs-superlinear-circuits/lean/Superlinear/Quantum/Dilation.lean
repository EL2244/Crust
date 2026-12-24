import Superlinear.Definitions.Channels
import Superlinear.Quantum.Closure
import Shared.Quantum.Mixed.Dilation
import Shared.Quantum.Mixed.Purification
import Shared.Quantum.Algorithms.Gram

/-! # Channels and mixed advice add no power (Lemma 20.2, Step 1)

Keep a purification of the state. The advice has one. A channel on `k` qubits has at most `4 ^ k` Kraus operators, so it
is a unitary on these qubits and `2 k` fresh ones, which join the environment. Each channel becomes exactly one
unitary. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Shared.Quantum Matrix Function
open Finset hiding sum_sumElim

variable {α β ι κ ε : Type} [Bits α] [Bits β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k s : ℕ}

/-! ## One channel -/

/-- A channel on some of the qubits applies each of its Kraus operators to each vector of a mixture. -/
theorem onQubits_mixture {η : Type} [Fintype ε] [Fintype η] (w : κ ↪ ι) (K : η → Op (κ → Bool))
    (ψ : ε → Ket (ι → Bool)) :
    onQubits w (fun ρ => ∑ j, K j * ρ * (K j)ᴴ) (∑ e, ketbra (ψ e) (ψ e)) =
      ∑ e, ∑ j, ketbra (onWires w (K j) *ᵥ ψ e) (onWires w (K j) *ᵥ ψ e) := by
  ext y z
  have block : (of fun u v => (∑ e, ketbra (ψ e) (ψ e)) (extend w u y) (extend w v z)) =
      ∑ e, ketbra (fun u => ψ e (overwrite w u y)) fun v => ψ e (overwrite w v z) := by
    ext u v
    rw [of_apply, Matrix.sum_apply, Matrix.sum_apply]
    rfl
  rw [onQubits, of_apply, block, sum_comm]
  simp only [Matrix.mul_sum, Matrix.sum_mul, conj_ketbra, Matrix.sum_apply]
  simp only [ketbra_def, of_apply, onWires_mulVec]

/-- **Stinespring's dilation.** The Kraus operators `K e` of a channel are blocks of one unitary on three times as many
qubits. The additional qubits start in zero and end in `e`. -/
theorem exists_unitary_dilation {Φ : Op (κ → Bool) → Op (κ → Bool)} (channel : IsChannel Φ) :
    ∃ (K : (κ ⊕ κ → Bool) → Op (κ → Bool)) (U : Op (κ ⊕ κ ⊕ κ → Bool)),
      (Φ = fun ρ => ∑ e, K e * ρ * (K e)ᴴ) ∧ IsUnitary U ∧
      ∀ v e u, U (Sum.elim v e) (Sum.elim u fun _ => false) = K e v u := by
  obtain ⟨V, isometry, dilates⟩ := channel.exists_isometry
  let K (e : κ ⊕ κ → Bool) : Op (κ → Bool) := of fun v u => V (v, e ∘ .inl, e ∘ .inr) u
  -- The columns of the isometry are orthonormal, so they extend to a unitary.
  have orthonormal : gram (fun u : κ → Bool => ket (Sum.elim u fun _ : κ ⊕ κ => false)) =
      gram fun u (z : κ ⊕ κ ⊕ κ → Bool) => K (z ∘ .inr) (z ∘ .inl) u := by
    funext u u'
    calc _ = (1 : Op (κ → Bool)) u u' := by
          rw [Shared.Quantum.gram, braket_ket_left, ket_apply, one_apply]
          exact if_congr ⟨fun same => congrArg (· ∘ Sum.inl) same, fun same => by rw [same]⟩ rfl rfl
      _ = (Vᴴ * V) u u' := by rw [isometry.conjTranspose_mul]
      _ = _ := by
          simp only [Shared.Quantum.gram, braket_def, Matrix.mul_apply, sum_sumElim, Fintype.sum_prod_type]
          rfl
  obtain ⟨U, unitary, columns⟩ := exists_unitary_of_gram_eq orthonormal
  refine ⟨K, U, funext fun ρ => ?_, unitary, fun v e u => ?_⟩
  · rw [dilates, sum_sumElim]
    exact (traceRight_dilation (fun e => of fun v u => V (v, e) u) ρ).trans (Fintype.sum_prod_type _)
  · exact congrFun ((mulVec_ket U _).symm.trans (columns u)) (Sum.elim v e)

/-! ## A circuit of channels -/

theorem Prepares.rename {ψ : α → Ket (ι → Bool)} (h : Prepares k ψ s) (e : ι ≃ κ) :
    Prepares k (fun x z => ψ x (z ∘ e)) s := by
  obtain ⟨ρ, _, _, name, advice, U, isState, gates, prepared⟩ := h
  refine ⟨ρ, inferInstance, inferInstance, name.trans e, advice, _, isState, gates.embed e.toEmbedding, fun x => ?_⟩
  dsimp only
  rw [prepared]
  exact (onWires_rename_mulVec e U fun z => inputState (bitsOf x) advice (z ∘ name)).symm

/-- `s` unitaries prepare a pure state that gives `ρ x` when the qubits `ε` of the environment are discarded. -/
def Purifies (k : ℕ) (ρ : α → Op (ι → Bool)) (s : ℕ) : Prop :=
  ∃ (ε : Type) (_ : Fintype ε) (_ : DecidableEq ε) (ψ : α → (ε → Bool) → Ket (ι → Bool)),
    Prepares k (fun x (z : ι ⊕ ε → Bool) => ψ x (z ∘ .inr) (z ∘ .inl)) s ∧ ∀ x, ρ x = ∑ e, ketbra (ψ x e) (ψ x e)

/-- Mixed advice is one half of pure advice. -/
theorem purifies_input [DecidableEq (Idx α)] {advice : Op (κ → Bool)} (density : IsDensity advice) :
    Purifies k (fun x : α => inputDensity (bitsOf x) advice) 0 := by
  obtain ⟨χ, isState, rfl⟩ := density.exists_purification
  refine ⟨κ, inferInstance, inferInstance, fun x e => inputState (bitsOf x) fun v => χ (v, e),
    ⟨κ ⊕ κ, inferInstance, inferInstance, (Equiv.sumAssoc _ _ _).symm, fun z => χ (z ∘ .inl, z ∘ .inr), 1, ?_, .one,
      fun x => by rw [one_mulVec]; rfl⟩, fun x => ?_⟩
  · exact (sum_sumElim _).trans ((Fintype.sum_prod_type fun p => ‖χ p‖ ^ 2).symm.trans isState)
  · ext y z
    simp only [inputDensity, traceRight, ketbra_def, inputState, of_apply, Matrix.sum_apply, Finset.mul_sum,
      Complex.star_def, map_mul, star_ket_apply]
    exact sum_congr rfl fun e _ => by ring

/-- One more channel is one more unitary. -/
theorem Purifies.gate {ρ : α → Op (ι → Bool)} (h : Purifies (3 * k) ρ s) {gate} (small : IsChannelOn k gate) :
    Purifies (3 * k) (fun x => gate (ρ x)) (s + 1) := by
  obtain ⟨ε, _, _, ψ, prepares, mixture⟩ := h
  obtain ⟨m, few, w, Φ, channel, rfl⟩ := small
  obtain ⟨K, U, rfl, unitary, blocks⟩ := exists_unitary_dilation channel
  -- The unitary acts on the qubits `w` and on `2 m` fresh ones.
  let wires : Fin m ⊕ Fin m ⊕ Fin m ↪ (ι ⊕ ε) ⊕ Fin m ⊕ Fin m := (w.trans Embedding.inl).sumMap (Embedding.refl _)
  have reads (y e j) : Sum.elim (Sum.elim y e) j ∘ wires = Sum.elim (y ∘ w) j (γ := Bool) := by
    funext i
    cases i <;> rfl
  have writes (u t y e j) :
      overwrite wires (Sum.elim u t) (Sum.elim (Sum.elim y e) j) = Sum.elim (Sum.elim (overwrite w u y) e) t := by
    refine ((eq_overwrite_iff ..).2 ⟨?_, by rw [reads, overwrite_comp]⟩).symm
    rintro ((i | i) | i) outside
    · exact overwrite_of_notMem w u y fun ⟨l, same⟩ => outside ⟨.inl l, congrArg (Sum.inl ∘ Sum.inl) same⟩
    · rfl
    · exact (outside ⟨.inr i, rfl⟩).elim
  have acts (x y e j) :
      (onWires wires U *ᵥ sideBySide (fun z => ψ x (z ∘ .inr) (z ∘ .inl)) zeros) (Sum.elim (Sum.elim y e) j) =
        (onWires w (K j) *ᵥ ψ x e) y := by
    rw [onWires_mulVec, onWires_mulVec, reads]
    refine (sum_sumElim _).trans (sum_congr rfl fun u _ => ?_)
    rw [Fintype.sum_eq_single (fun _ => false) fun t other => by simp [writes, sideBySide, zeros, ket_def, other]]
    simp [writes, sideBySide, zeros, ket_def, blocks]
  have extended := (prepares.extend (isState_ket fun _ => false)
    (hasGates_onWires wires (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) unitary)).rename
    (Equiv.sumAssoc _ _ _)
  refine ⟨ε ⊕ Fin m ⊕ Fin m, inferInstance, inferInstance, fun x e => onWires w (K (e ∘ .inr)) *ᵥ ψ x (e ∘ .inl),
    Eq.mp (congrArg (Prepares (3 * k) · (s + 1)) (funext fun x => funext fun z => ?_)) extended, fun x => ?_⟩
  · have regroup : z ∘ Equiv.sumAssoc _ _ _ = Sum.elim (Sum.elim (z ∘ .inl) (z ∘ .inr ∘ .inl)) (z ∘ .inr ∘ .inr) := by
      funext i
      rcases i with (i | i) | i <;> rfl
    rw [regroup]
    exact acts x _ _ _
  · dsimp only
    rw [mixture, onQubits_mixture, sum_sumElim (ι := ε)]
    rfl

theorem Purifies.circuit {ρ : α → Op (ι → Bool)} (h : Purifies (3 * k) ρ s)
    (gates : List (Op (ι → Bool) → Op (ι → Bool))) (small : ∀ gate ∈ gates, IsChannelOn k gate) :
    Purifies (3 * k) (fun x => gates.foldl (fun ρ gate => gate ρ) (ρ x)) (s + gates.length) := by
  induction gates generalizing ρ s with
  | nil => exact h
  | cons gate gates ih =>
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact ih (h.gate (small gate List.mem_cons_self)) fun later mem => small later (List.mem_cons_of_mem _ mem)

/-- A unitary gate, as a channel. -/
def asChannel (g : PlacedGate (gatesOn k) ι) : Op (ι → Bool) → Op (ι → Bool) :=
  onQubits g.wires fun ρ => g.gate.matrix * ρ * g.gate.matrixᴴ

theorem foldl_asChannel (C : QCircuit (gatesOn k) ι) (ψ : Ket (ι → Bool)) :
    (C.map asChannel).foldl (fun ρ gate => gate ρ) (ketbra ψ ψ) = ketbra (C.op *ᵥ ψ) (C.op *ᵥ ψ) := by
  induction C generalizing ψ with
  | nil => rw [QCircuit.op, one_mulVec]; rfl
  | cons g C ih =>
    have first : asChannel g (ketbra ψ ψ) = ketbra (g.op *ᵥ ψ) (g.op *ᵥ ψ) := by
      simpa [asChannel, PlacedGate.op] using onQubits_mixture g.wires (fun _ : Unit => g.gate.matrix) fun _ : Unit => ψ
    rw [List.map_cons, List.foldl_cons, first, ih, mulVec_mulVec, QCircuit.op]

end Quantum

open Complexity Shared.Quantum Quantum Matrix
variable {α β : Type} [Bits α] [Bits β] {k s : ℕ} {f : α → Law β}

/-- A circuit of channels is a circuit of equally many unitaries, each on three times as many qubits. -/
theorem HasChannelCirc.hasQuantumCirc (h : HasChannelCirc k f s) : HasQuantumCirc (3 * k) f s := by
  classical
  obtain ⟨a, advice, gates, output, density, small, size, outcome⟩ := h
  obtain ⟨ε, _, _, ψ, prepares, mixture⟩ := (purifies_input (α := α) density).circuit gates small
  refine HasQuantumCirc.mono (s := 0 + gates.length) ?_ (by omega)
  refine hasQuantumCirc_iff.2 ⟨(Idx α ⊕ Fin a) ⊕ ε, inferInstance, inferInstance,
    fun x z => ψ x (z ∘ Sum.inr) (z ∘ Sum.inl), Sum.inl ∘ output, prepares, fun x => measures_iff.2 fun E => ?_⟩
  dsimp only at mixture
  rw [outcome x E, mixture x, expectation_sum_right, outcomeProb_eq, sum_sumElim, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [expectation_proj_ketbra, outcomeProb_eq]
  rfl

/-- Conversely, a unitary is a channel. -/
theorem HasQuantumCirc.hasChannelCirc (h : HasQuantumCirc k f s) : HasChannelCirc k f s := by
  classical
  obtain ⟨a, advice, C, output, isState, size, outcome⟩ := h
  refine ⟨a, ketbra advice advice, C.map asChannel, output, isState.isDensity, fun gate mem => ?_,
    by rwa [List.length_map], fun x E => ?_⟩
  · obtain ⟨g, -, rfl⟩ := List.mem_map.1 mem
    exact ⟨_, g.mem.1, g.wires, _, IsIsometry.isChannel g.mem.2, rfl⟩
  · have start : inputDensity (bitsOf x) (ketbra advice advice) =
        ketbra (inputState (bitsOf x) advice) (inputState (bitsOf x) advice) := by
      ext y z
      simp only [inputDensity, inputState, ketbra_def, ket_def, of_apply]
      split_ifs <;> simp
    rw [outcome, start, foldl_asChannel, expectation_proj_ketbra]

end Superlinear
