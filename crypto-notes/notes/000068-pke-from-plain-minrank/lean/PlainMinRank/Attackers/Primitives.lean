import PlainMinRank.Attackers.Circuits
import PlainMinRank.Garbling.Parts
import Shared.Cryptography.Levels

/-! # Pads and hinting circuits, against circuits and against tests -/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

variable {𝒞 : Circuits} {S S' K : ℕ} {ε ε' : ℝ}

theorem Circuits.monotonic_allShapesAreHard (𝒞 : Circuits) (C : ℕ) (e : ℝ) : Monotonic (𝒞.AllShapesAreHard C e) := by
  intro t S S' ε ε' h hS hε
  constructor <;> intros <;> refine Indist.mono ?_ hS hε
  · apply h.support <;> assumption
  · apply h.twoSided <;> assumption

section Pads
variable {V : Type} [AddCommGroup V] [Module F2 V] [Bits V] [Finite V] {noise : Set V}

theorem Circuits.HasPad.mono (h : 𝒞.HasPad K noise S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : 𝒞.HasPad K noise S' ε' :=
  h.imp fun _ h => ⟨h.1, h.2.mono hS hε⟩

variable [LinearBits V]

theorem Circuits.HasPad.pad (h : 𝒞.HasPad K noise S' ε) (hε : 0 ≤ ε) (size : 14 * ((K + 1) * len V + 1) * S ≤ S') :
    (𝒞.tests S).Pad ε K noise := by
  obtain ⟨P, small, h⟩ := h
  exact .of (μ := P) (σ := fun x => x.1) (Y := fun x => codeword x.1 x.2.1 + x.2.2)
    (h.near hε (by simpa [Nat.succ_mul K] using size)) (fun x => x.1) (by simp)
    fun x hx => ⟨_, small x hx, x.2.1, (add_add_cancel_right _ _).symm⟩

theorem Tests.Pad.hasPad (h : (𝒞.tests S').Pad ε K noise) (size : S ≤ S') (short : (K + 1) * len V ≤ S') :
    𝒞.HasPad K noise S ε := by
  obtain ⟨Ω, μ, A, s, E, small, h⟩ := h
  refine ⟨μ.map fun ω => (A ω, s ω, E ω), fun x hx => ?_, h.near.indist size (by simpa [Nat.succ_mul K] using short)⟩
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 hx
  exact small ω

end Pads

/-- Two types whose elements are the same strings of bits look the same to a circuit. -/
theorem Circuits.Indist.rename {X Y : Type} [Bits X] [Bits Y] {μ ν : Law X} (h : 𝒞.Indist μ ν S' ε) (f : X → Y)
    (same : ∀ j, ∃ i, ∀ x, bit i x = bit j (f x)) (size : S + 4 * len Y ≤ S') : 𝒞.Indist (μ.map f) (ν.map f) S ε :=
  h.map (IsProj.hasCirc (s := 0) fun j => .inl ((same j).imp fun _ => funext)) size

/-- Discarding all noisy codewords but one. -/
theorem Circuits.LooksUniform.one_codeword {m b r v : ℕ} (h : 𝒞.LooksUniform (supportLearning m b K r v) S' ε) (pos : 0 < v)
    (size : S + 4 * ((K + 1) * (m * b)) ≤ S') : 𝒞.LooksUniform (minRank m b K r) S ε := by
  let first : Fin v := ⟨0, pos⟩
  have one (X : Type) [Finite X] [Nonempty X] : unif X = (unif (Fin v → X)).map (· first) := by
    rw [unif_pi, Law.pi_map_apply]
  refine (Circuits.Indist.rename h (fun w => (w.1, w.2 first)) ?_ ?_).congr ?_ ?_
  · rintro (j | j)
    exacts [⟨.inl j, fun _ => rfl⟩, ⟨.inr ⟨first, j⟩, fun _ => rfl⟩]
  · simpa only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin, mul_one, add_one_mul] using size
  · rw [minRank, one (Str K), one (Mat r b)]
    rfl
  · rw [← unif_prod_unif, ← unif_prod_unif, one (Mat m b)]
    rfl

/-- A bound on the length of a hinting circuit with its labels. -/
def hintLength (M g k : ℕ) : ℕ := (2 * g + 1 + 3 * (M * k)) * (1 + M + g)

theorem len_hint_le (M g k : ℕ) :
    len (((∀ v : Fin g, Form M v × Form M v) × Form M g × (Fin M → Fin k → Form M g)) × (Fin M → F2 → Str k)) ≤
      hintLength M g k := by
  have gates : len (∀ v : Fin g, Form M v × Form M v) ≤ ∑ _v : Fin g, 2 * (1 + M + g) :=
    len_pi.trans_le (Finset.sum_le_sum fun v _ => by simp; omega)
  rw [len_prod, len_prod]
  generalize len (∀ v : Fin g, Form M v × Form M v) = n at gates
  simp [hintLength] at gates ⊢
  nlinarith [Nat.zero_le (M * k * M), Nat.zero_le (M * k * g)]

variable {c M k : ℕ}

theorem Circuits.HasHintingCircuit.mono (h : 𝒞.HasHintingCircuit c M k S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    𝒞.HasHintingCircuit c M k S' ε' := h.imp fun _ h => ⟨h.1, h.2.mono hS hε⟩

theorem Circuits.HasHintingCircuits.mono {N : ℕ} (h : 𝒞.HasHintingCircuits c M N S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    𝒞.HasHintingCircuits c M N S' ε' := ⟨h.1, fun k two le => (h.2 k two le).mono hS hε⟩

theorem Circuits.HasPrimitives.mono {κ : Constants} {B N : ℕ} (h : 𝒞.HasPrimitives κ B N S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    𝒞.HasPrimitives κ B N S' ε' where
  pads l d g even h₁ h₂ h₃ h₄ h₅ := (h.pads l d g even h₁ h₂ h₃ h₄ h₅).mono hS hε
  planted l low high := (h.planted l low high).imp fun _ h => ⟨Circuits.Indist.mono h.1 hS hε, h.2⟩
  hints := h.hints.imp fun _ h => ⟨h.1, h.2.mono hS hε⟩

theorem Circuits.HasHintingCircuit.hint (h : 𝒞.HasHintingCircuit c M k S' ε) (hε : 0 ≤ ε) (pos : 0 < S)
    (size : 18 * (hintLength M ((M * k) ^ c / 2) k + 1) * S ≤ S') : (𝒞.tests S).Hint ε M ((M * k) ^ c / 2) k := by
  obtain ⟨P, hides, h⟩ := h
  have short := len_hint_le M ((M * k) ^ c / 2) k
  have renamed := h.rename (S := 14 * (hintLength M ((M * k) ^ c / 2) k + 1) * S)
    (fun x => ((x.1.gate, x.1.hidden, x.1.label), x.2)) (fun j => ⟨j, fun _ => by cases j <;> rfl⟩) (by nlinarith)
  exact ⟨P, fun τ x => hides τ x.1 x.2, renamed.near hε (by gcongr)⟩

theorem Tests.Hint.hasHintingCircuit (h : (𝒞.tests S').Hint ε M ((M * k) ^ c / 2) k)
    (size : S + 4 * hintLength M ((M * k) ^ c / 2) k ≤ S') : 𝒞.HasHintingCircuit c M k S ε := by
  obtain ⟨P, hides, h⟩ := h
  have short := len_hint_le M ((M * k) ^ c / 2) k
  have short' : len (XorAndCircuit M ((M * k) ^ c / 2) k × (Fin M → F2 → Str k)) ≤ _ := short
  exact ⟨P, fun τ u C => hides τ (u, C), (h.indist le_rfl (by omega)).rename
    (fun x => (XorAndCircuit.mk x.1.1 x.1.2.1 x.1.2.2, x.2)) (fun j => ⟨j, fun _ => by cases j <;> rfl⟩) (by omega)⟩

end PlainMinRank
