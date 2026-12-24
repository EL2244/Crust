import DecodingToLWE.Attackers.QuantumCircuits
import DecodingToLWE.Definitions.Attackers
import Shared.Complexity.Circuit.OnBits
import Shared.Cryptography.Indist
import Shared.Quantum.Circuits.Indist

/-! # What Boolean and quantum circuits have in common

The proof needs three facts about a kind of attackers: they can run Boolean circuits, they can be composed, and they can keep a
copy of their classical input. For quantum circuits each costs a constant number of gates per gate or wire. The reductions
use nothing else about attackers, except in the game for encryption. -/

noncomputable section
namespace DecodingToLWE.Attackers
open Complexity Cryptography Shared.Quantum
variable {𝒜 : Attackers} {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {s t : ℕ} {δ : ℝ}

/-- An attacker of size `s` computes the randomized map `f`. -/
def Computes (𝒜 : Attackers) (f : X → Law Y) (s : ℕ) : Prop :=
  match 𝒜 with
  | classical => ∃ g : X → Y, HasCirc g s ∧ f = fun x => .pure (g x)
  | quantum G _ advice => HasQCirc G advice f s

theorem Computes.mono {f : X → Law Y} (h : 𝒜.Computes f s) (le : s ≤ t) : 𝒜.Computes f t := by
  cases 𝒜 with
  | «classical» => exact Exists.imp (fun _ h => ⟨h.1.mono le, h.2⟩) h
  | quantum => exact HasQCirc.mono h le

/-- Doing nothing is free. -/
protected theorem Computes.id : 𝒜.Computes (Law.pure : X → Law X) 0 := by
  cases 𝒜 with
  | «classical» => exact ⟨_, IsProj.id.hasCirc, rfl⟩
  | quantum => exact hasQCirc_id

/-- Attackers can run Boolean circuits. -/
theorem Computes.of_circ {f : X → Y} (h : HasCirc f s) : 𝒜.Computes (fun x => .pure (f x)) (1200 * (s + len Y)) := by
  cases 𝒜 with
  | «classical» => exact ⟨f, h.mono (by omega), rfl⟩
  | quantum _ gates => exact gates.of_circ h

/-- Attackers can be composed. -/
theorem Computes.comp {f : X → Law Y} {g : Y → Law Z} (hf : 𝒜.Computes f s) (hg : 𝒜.Computes g t) :
    𝒜.Computes (fun x => (f x).bind g) (s + t + 2 * len Y) := by
  cases 𝒜 with
  | «classical» =>
    obtain ⟨f, hf, rfl⟩ := hf
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨_, (hg.comp hf).mono (by omega), rfl⟩
  | quantum _ gates => exact gates.comp hf hg

/-- The second attacker may also see the input. -/
theorem Computes.bind {f : X → Law Y} {g : X × Y → Law Z} (hf : 𝒜.Computes f s) (hg : 𝒜.Computes g t) :
    𝒜.Computes (fun x => (f x).bind fun y => g (x, y)) (s + t + 4 * (len X + len Y)) := by
  cases 𝒜 with
  | «classical» =>
    obtain ⟨f, hf, rfl⟩ := hf
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨_, (hf.share hg).mono (by omega), rfl⟩
  | quantum _ gates => exact gates.bind hf hg

/-! ## Hardness in these terms -/

/-- Two laws are indistinguishable if no attacker has much advantage. -/
theorem indist_iff {μ ν : Law X} : 𝒜.Indist μ ν s δ ↔ ∀ D, 𝒜.Computes D s → advantage D μ ν ≤ δ := by
  cases 𝒜 with
  | «classical» => exact ⟨by rintro h _ ⟨D, hD, rfl⟩; exact h D hD, fun h D hD => h _ ⟨D, hD, rfl⟩⟩
  | quantum => exact Iff.rfl

/-- An attacker rarely finds an unpredictable value. -/
theorem Unpredictable.success_le {μ : Law (X × Y)} (h : 𝒜.Unpredictable μ s δ) {A : X → Law Y} (hA : 𝒜.Computes A s) :
    (μ.ex fun p => (A p.1).pr (· = p.2)) ≤ δ := by
  cases 𝒜 with
  | «classical» => obtain ⟨A, hA, rfl⟩ := hA; exact h A hA
  | quantum => exact QUnpredictable.success_le h hA

/-- The converse. A quantum circuit may output any string, so here the answers need not encode an element of `Y`. -/
theorem unpredictable_of_bits {μ : Law (X × Y)}
    (h : ∀ A : X → Law (Idx Y → F2), 𝒜.Computes A s → (μ.ex fun p => (A p.1).pr (· = bits p.2)) ≤ δ) :
    𝒜.Unpredictable μ s δ := by
  cases 𝒜 with
  | «classical» =>
    exact fun A hA => (μ.pr_mono (E' := fun p => bits (A p.1) = bits p.2) fun _ => congrArg bits).trans
      (h _ ⟨_, hasCirc_bits.2 hA, rfl⟩)
  | quantum => exact fun A hA => (μ.ex_mono fun p => (A p.1).pr_mono (E' := (· = bits p.2)) fun _ => funext).trans (h A hA)

end DecodingToLWE.Attackers
