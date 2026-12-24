import UnconditionalEncryption.Channels.Dilation

/-!
# Channels and unitaries make the same adversaries

Mixed advice is one half of a pure state, and each of the two phases has a dilation with its own environment. The other half of
the advice and the two environments become further ancillas, which are free. Conversely, a unitary is a channel.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Function Matrix Shared.Quantum
open Superlinear.Quantum (onQubits_mixture)

variable {ℓ k : ℕ} {S : Scheme ℓ}

/-- An adversary made of channels is matched by one made of no more unitaries. -/
theorem ChannelAdversary.exists_unitary (A : ChannelAdversary S k) :
    ∃ Q : QuantumAdversary S (3 * k), Q.size ≤ A.size ∧ Q.advantage = A.advantage := by
  obtain ⟨χ, isState, purifies⟩ := A.advice_isDensity.exists_purification
  obtain ⟨ε₁, _, _, K₁, dilates₁, runs₁⟩ := A.choose.exists_dilation
  obtain ⟨ε₂, _, _, K₂, dilates₂, runs₂⟩ := A.guess.exists_dilation
  -- Her memory, given the other half `r` of the advice and the first environment `e`.
  let μ (pk : Str S.pkLength) (m : F2 → Str ℓ) (r e) : Ket (Fin S.pkLength ⊕ Fin A.ancillas → Bool) :=
    proj (fun z => ∀ β i, z (A.messages β i) = F2.toBool (m β i)) *ᵥ K₁ e *ᵥ inputState (F2.toBool ∘ pk) fun v => χ (v, r)
  have prob_eq (pk m c β) : A.prob pk m c β =
      ∑ r, ∑ e, ∑ e', outcomeProb (K₂ e' *ᵥ inputState (F2.toBool ∘ c) (μ pk m r e)) fun z => z A.output = F2.toBool β := by
    have advice : A.advice = mixture fun r v => χ (v, r) := by
      ext y z
      simp only [← purifies, traceRight, mixture, ketbra_def, of_apply, Matrix.sum_apply]
    simp only [prob, memory]
    rw [advice, inputDensity_mixture, runs₁, proj_mixture, inputDensity_mixture, runs₂, expectation_mixture,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- The new ancillas are the two halves of the advice and the two environments.
  obtain ⟨a, ⟨name⟩⟩ : ∃ a, Nonempty (((Fin A.ancillas ⊕ Fin A.ancillas) ⊕ ε₁) ⊕ ε₂ ≃ Fin a) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let main : _ → Fin S.pkLength ⊕ Fin a := Sum.map id fun i => name (.inl (.inl (.inl i)))
  let half (i : Fin A.ancillas) : Fin S.pkLength ⊕ Fin a := .inr (name (.inl (.inl (.inr i))))
  let env₁ (i : ε₁) : Fin S.pkLength ⊕ Fin a := .inr (name (.inl (.inr i)))
  let env₂ (i : ε₂) : Fin S.pkLength ⊕ Fin a := .inr (name (.inr i))
  have partition : Bijective
      (Sum.elim (Sum.elim (Sum.map (@id (Fin S.ctLength)) main) (.inr ∘ env₂)) (.inr ∘ Sum.elim half env₁)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by simp [Injective, main, half, env₁, env₂], ?_⟩
    have count := Fintype.card_congr name
    simp only [Fintype.card_sum] at count ⊢
    omega
  obtain ⟨_, ⟨C₁, size₁, rfl⟩, first⟩ :=
    dilates₁.place main env₁ (Sum.elim half env₂) (by simp [Injective, main, half, env₁, env₂])
  obtain ⟨_, ⟨C₂, size₂, rfl⟩, second⟩ := dilates₂.place _ _ _ partition.injective
  let advice := sideBySide (sideBySide (fun z => χ (z ∘ Sum.inl, z ∘ Sum.inr)) (zeros (ι := ε₁))) (zeros (ι := ε₂))
  have pure : IsState advice := .sideBySide (.sideBySide
    ((Shared.Quantum.sum_sumElim _).trans ((Fintype.sum_prod_type fun p => ‖χ p‖ ^ 2).symm.trans isState)) (isState_ket _))
    (isState_ket _)
  let Q : QuantumAdversary S (3 * k) :=
    { ancillas := a
      advice z := advice (z ∘ name)
      advice_isState := ((name.symm.arrowCongr (.refl Bool)).sum_comp fun z => ‖advice z‖ ^ 2).trans pure
      choose := C₁, messages β i := main (A.messages β i), guess := C₂, output := A.output.map id main }
  refine ⟨Q, Nat.add_le_add size₁ size₂, ?_⟩
  suffices same : ∀ pk m c β, Q.prob pk m c β = A.prob pk m c β by simp only [QuantumAdversary.advantage, advantage, same]
  intro pk m c β
  -- After the first phase, the second environment is still fresh.
  have unmeasured : Q.choose.op *ᵥ inputState (F2.toBool ∘ pk) Q.advice =
      fun z => (K₁ (z ∘ env₁) *ᵥ inputState (F2.toBool ∘ pk) fun v => χ (v, z ∘ half)) (z ∘ main) * zeros (z ∘ env₂) := by
    refine ((congrArg _ (funext fun z => ?_)).trans
      (first fun r => zeros (r ∘ .inr) • inputState (F2.toBool ∘ pk) fun v => χ (v, r ∘ .inl))).trans (funext fun z => ?_)
    · have reorder (x y e e' : ℂ) : x * (y * e * e') = e' * (x * y) * e := by ring
      exact reorder _ _ _ _
    · rw [mulVec_smul]
      exact mul_comm _ _
  have measured (z) : Q.memory pk m z = μ pk m (z ∘ half) (z ∘ env₁) (z ∘ main) * zeros (z ∘ env₂) := by
    classical
    rw [QuantumAdversary.memory, unmeasured]
    simp only [μ, proj_mulVec, ite_mul, zero_mul]
    rfl
  -- So the second phase can use it.
  let ψ (r : Fin A.ancillas ⊕ ε₁ → Bool) := inputState (F2.toBool ∘ c) (μ pk m (r ∘ .inl) (r ∘ .inr))
  have challenged : inputState (F2.toBool ∘ c) (Q.memory pk m) =
      fun z => ψ (z ∘ .inr ∘ Sum.elim half env₁) (z ∘ Sum.map id main) * zeros (z ∘ .inr ∘ env₂) := by
    funext z
    rw [inputState, measured]
    exact (mul_assoc _ _ _).symm
  rw [QuantumAdversary.prob, challenged, prob_eq]
  refine (congrArg (outcomeProb · _) (second ψ)).trans ?_
  exact (outcomeProb_place partition (fun r e => K₂ e *ᵥ ψ r) fun z => z A.output = F2.toBool β).trans
    (Shared.Quantum.sum_sumElim _)

theorem channels_add_no_power : ChannelsAddNoPower := by
  intro ℓ arity S T ε secure A small
  obtain ⟨Q, size_le, same⟩ := A.exists_unitary
  exact same ▸ secure Q ((Nat.cast_le.2 size_le).trans small)

/-! ## The converse -/

theorem exists_channelCircuit {ι : Type} [Fintype ι] [DecidableEq ι] (C : QCircuit (gatesOn k) ι) :
    ∃ C' : ChannelCircuit k ι, C'.length = C.length ∧ ∀ ψ : Unit → _, C'.run (mixture ψ) = mixture fun j => C.op *ᵥ ψ j := by
  induction C with
  | nil => exact ⟨[], rfl, fun ψ => by simp only [QCircuit.op, one_mulVec]; rfl⟩
  | cons g C ih =>
    obtain ⟨C', length, runs⟩ := ih
    refine ⟨⟨_, _, g.mem.1, g.wires, _, IsIsometry.isChannel g.mem.2, rfl⟩ :: C', congrArg (· + 1) length, fun ψ => ?_⟩
    simp only [QCircuit.op, ← mulVec_mulVec]
    refine (congrArg C'.run ?_).trans (runs fun j => g.op *ᵥ ψ j)
    simpa [mixture, PlacedGate.op] using onQubits_mixture g.wires (fun _ : Unit => g.gate.matrix) ψ

/-- Every adversary made of unitaries is one made of channels, with the same size and advantage. -/
theorem channels_simulate_unitaries (Q : QuantumAdversary S k) :
    ∃ A : ChannelAdversary S k, A.size = Q.size ∧ A.advantage = Q.advantage := by
  obtain ⟨C₁, size₁, runs₁⟩ := exists_channelCircuit Q.choose
  obtain ⟨C₂, size₂, runs₂⟩ := exists_channelCircuit Q.guess
  refine ⟨⟨Q.ancillas, mixture fun _ : Unit => Q.advice, by simpa [mixture] using Q.advice_isState.isDensity, C₁, Q.messages,
    C₂, Q.output⟩, congrArg₂ (· + ·) size₁ size₂, ?_⟩
  refine congrArg (· - 1 / 2) (Law.ex_congr _ fun ⟨β, x, y⟩ => Finset.sum_congr rfl fun m _ => ?_)
  simp only [ChannelAdversary.prob, ChannelAdversary.memory]
  rw [inputDensity_mixture, runs₁, proj_mixture, inputDensity_mixture, runs₂, expectation_mixture]
  exact Fintype.sum_unique _

end UnconditionalEncryption
