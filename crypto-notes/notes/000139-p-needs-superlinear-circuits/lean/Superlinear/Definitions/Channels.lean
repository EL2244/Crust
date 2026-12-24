import Superlinear.Definitions
import Shared.Quantum.Definitions.Mixed

/-! # Quantum circuits with mixed states

This is the model of Aharonov, Kitaev and Nisan, with free ancillas and quantum advice. A gate is any channel on at most
`k` qubits, so it can also measure them, reset them and toss coins. At the end the output qubits are measured.

The paper's circuits (Definition 7.2) are of this kind, with `k = 4`. Give each wire a qubit, and count all but the
inputs as advice. A gate touches only the two wires that it reads and the two that it writes. Its copying and measuring
of classical wires are part of the channel. -/

noncomputable section
namespace Superlinear
open Complexity Shared.Quantum Matrix

variable {ι κ α β : Type} [Bits α] [Bits β]

/-- `Φ ⊗ id`: the map `Φ` on the distinct qubits `w`, and the identity on the others. Here `extend w u y` is the string
`y` with `u` written in the places `w`. -/
def onQubits (w : κ ↪ ι) (Φ : Op (κ → Bool) → Op (κ → Bool)) (ρ : Op (ι → Bool)) : Op (ι → Bool) :=
  of fun y z => Φ (of fun u v => ρ (Function.extend w u y) (Function.extend w v z)) (y ∘ w) (z ∘ w)

/-- `gate` applies a channel to at most `k` of the qubits. -/
def IsChannelOn (k : ℕ) (gate : Op (ι → Bool) → Op (ι → Bool)) : Prop :=
  ∃ m ≤ k, ∃ (w : Fin m ↪ ι) (Φ : Op (Fin m → Bool) → Op (Fin m → Bool)), IsChannel Φ ∧ gate = onQubits w Φ

/-- The state `|x⟩⟨x| ⊗ advice`. -/
def inputDensity [Fintype ι] (x : ι → Bool) (advice : Op (κ → Bool)) : Op (ι ⊕ κ → Bool) :=
  of fun y z => ket x (y ∘ .inl) * ket x (z ∘ .inl) * advice (y ∘ .inr) (z ∘ .inr)

open Classical in
/-- On every input `x`, one circuit of at most `s` channels, each on at most `k` qubits, has the output distribution
`f x`. The advice is any mixed state of any number of qubits. -/
def HasChannelCirc (k : ℕ) (f : α → Law β) (s : ℕ) : Prop :=
  letI := Fintype.ofFinite (Idx α)
  ∃ (a : ℕ) (advice : Op (Fin a → Bool)) (gates : List _) (output : Idx β → Idx α ⊕ Fin a),
    IsDensity advice ∧ (∀ gate ∈ gates, IsChannelOn k gate) ∧ gates.length ≤ s ∧
    ∀ (x : α) (E : (Idx β → Bool) → Prop), (f x).pr (fun y => E (bitsOf y)) =
      expectation (proj fun z => E (z ∘ output)) (gates.foldl (fun ρ gate => gate ρ) (inputDensity (bitsOf x) advice))

end Superlinear
