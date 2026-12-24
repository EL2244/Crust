import Shared.Quantum.Circuits.Measuring
import Shared.Quantum.Definitions.PublicKey

/-! # A check on the chosen-ciphertext game

A scheme that shows its message is broken by an attacker of size two, however long its keys and ciphertexts are. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function Complexity Cryptography
variable {G : Set QGate} {n p c : ℕ} {κ SK : Type} [Fintype κ] [DecidableEq κ]

theorem measureBits_ket (w : κ → Fin n) (z : Fin n → Bool) (x : κ → F2) (hx : ∀ j, z (w j) = decide (x j = 1))
    {rest : (κ → F2) → Ket (Fin n → Bool) → ℝ} (zero : ∀ y, rest y 0 = 0) : measureBits w (ket z) rest = rest x (ket z) := by
  have inj : ∀ u v : F2, decide (u = 1) = decide (v = 1) → u = v := by decide
  have inside {E : (Fin n → Bool) → Prop} (h : E z) : proj E *ᵥ ket z = ket z := by
    classical
    ext y; rw [proj_mulVec]; by_cases e : y = z <;> simp [ket_def, e, h]
  have outside {E : (Fin n → Bool) → Prop} (h : ¬E z) : proj E *ᵥ ket z = 0 := by
    classical
    ext y; rw [proj_mulVec]; by_cases e : y = z <;> simp [ket_def, e, h]
  refine (sum_eq_single x (fun y _ ne => ?_) (by simp)).trans (congrArg (rest x) (inside hx))
  exact (congrArg (rest y) (outside fun h => ne (funext fun j => inj _ _ ((h j).symm.trans (hx j))))).trans (zero y)

/-- A scheme whose ciphertexts show the message at the position `j` is not secure. -/
theorem not_postQuantumCCA_of_clear (hG : toffoliHadamard ⊆ G) (advice : Advice) (E : Encryption (Str p) SK F2 (Str c)) (j : Fin c)
    (clear : ∀ pk m, ∀ y ∈ (E.enc pk m).support, y j = m) {ε : ℝ} (hε : ε < 1) : ¬PostQuantumCCA G advice E 2 ε := by
  -- The attacker has one ancilla, which it sets to 1. It offers the messages 0 and 1, and reads the answer at position `j`.
  obtain ⟨key, challenge, extra, disjoint, keyExtra, challengeExtra⟩ :
      ∃ (key : Idx (Str p) ↪ Fin (p + c + 1)) (challenge : Idx (Str c) ↪ Fin (p + c + 1)) (extra : Fin (p + c + 1)),
        (∀ i j, key i ≠ challenge j) ∧ (∀ i, key i ≠ extra) ∧ ∀ j, challenge j ≠ extra := by
    obtain ⟨e⟩ : Nonempty ((Idx (Str p) ⊕ Idx (Str c)) ⊕ Unit ↪ Fin (p + c + 1)) :=
      Embedding.nonempty_of_card_le (by simp [card_idx])
    exact ⟨Embedding.inl.trans (Embedding.inl.trans e), Embedding.inr.trans (Embedding.inl.trans e), e (.inr ()),
      fun _ _ h => Sum.inl_ne_inr (Sum.inl.inj (e.injective h)), fun _ h => Sum.inl_ne_inr (e.injective h),
      fun _ h => Sum.inl_ne_inr (e.injective h)⟩
  obtain ⟨i, read⟩ : ∃ i : Idx (Str c), ∀ y : Str c, bit i y = y j := ⟨⟨j, ()⟩, fun _ => rfl⟩
  let flip : PlacedGate G (Fin (p + c + 1)) := ⟨.not, hG (reversibleGates_subset not_mem_reversibleGates), wire₁ extra⟩
  let messages (b : F2) := if b = 1 then extra else challenge i
  let A : CCAAttacker G p c :=
    { qubits := p + c + 1, start := zeros, key, choose := [.gate flip], messages, challenge, guess := [], output := challenge i
      disjoint
      blank := fun z h => by
        obtain rfl : z = fun _ => false := by_contra fun e => h (ket_of_ne e)
        exact ⟨fun _ => rfl, fun _ => rfl⟩ }
  have play (b : F2) (pk : Str p) (dec) : A.play b pk (E.enc pk) dec = if b = 1 then 1 else 0 := by
    obtain ⟨z, state, one, zero⟩ : ∃ z, flip.op *ᵥ writeBits key pk *ᵥ zeros = ket z ∧ z extra = true ∧ z (challenge i) = false := by
      rw [zeros, writeBits, basisMap_mulVec_ket, show flip.op = _ from onWires_not (wire₁ extra), basisMap_mulVec_ket]
      exact ⟨_, rfl, by simp [keyExtra], by simp [challengeExtra, disjoint]⟩
    change (measureBits messages (flip.op *ᵥ writeBits key pk *ᵥ zeros) fun m ψ =>
      (E.enc pk (m b)).ex fun y => outcomeProb (writeBits challenge y *ᵥ ψ) fun z => z (challenge i) = true) = _
    rw [state, measureBits_ket messages z (fun b => b) (fun b => by by_cases e : b = 1 <;> simp [messages, e, one, zero])
      fun _ => by simp [outcomeProb]]
    refine (Law.ex_congr_support _ fun y hy => ?_).trans (Law.ex_const _ _)
    rw [writeBits, basisMap_mulVec_ket, outcomeProb_ket]
    exact if_congr (by simp [zero, read, clear pk b y hy]) rfl rfl
  intro secure
  have bound := secure A (by simp [CCAAttacker.size, A]) (Advice.allows_iff.2 Advice.permits_zeros)
  simp [CCAAttacker.accepts, play] at bound
  linarith

end Shared.Quantum
