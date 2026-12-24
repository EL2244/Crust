import ShannonKEM.GeneralForm.Transform
import ShannonKEM.Quantum.Games.Stages
/-!
# What the quantum proof needs to know about the scheme

The bias of the sampler, the failure bound, and the cost of an encryption. They are proved in
`Quantum/Facts.lean`, from the classical part.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum

namespace Params
variable (P : Params)

/-- The probability that the message of `x` is not decrypted, if the sender's randomness consists of
`n` uniform blocks. -/
def Implementation.failureRate {P : Params} (X : P.Implementation) (n : ℕ) (H : P.Hash)
    (sk : P.SecretKey) (x : P.Point) : ℝ :=
  (unif (Fin n → Bits (Fin 1088))).pr fun c =>
    X.decrypt H sk (encryptWith H (publicKey H sk) x (flat c)) ≠ x ∘ inr

/-- Once the key, the rows and the masks are fixed, even the worst message fails at a rate `p` whose
mean is at most `δ`. -/
def WorstMessageRarelyFails (δ : ℝ) : Prop :=
  ∀ (X : P.Implementation) (seed ζ : Seed) (n : ℕ), P.ℓB * P.t / 17 + 3 ≤ n →
    ∃ p : (Fin P.ℓA → P.SecretVector) → P.Hash → ℝ,
      (∀ e H x, X.failureRate n H ⟨seed, e, ζ⟩ x ≤ p e H) ∧
      (∀ e (H H' : P.Hash), (∀ q, useOf q = 1 ∨ useOf q = 2 → H q = H' q) → p e H = p e H') ∧
      P.keyVectors.ex (fun e => (unif P.Hash).ex (p e)) ≤ δ

/-- A circuit with so many gates and hash queries computes `f` from a public key and a point. -/
def HasHashCircuit {Out : Type} (gates queries : ℕ)
    (f : P.Hash → P.PublicKey → P.Point → Bits Out) : Prop :=
  ∀ h, ∃ M : Program P.HashInput (Fin 1088) Out (P.KeyPosition ⊕ Fin 256 ⊕ Fin P.m),
    Transform.IsCircuit M ∧ M.cost h ≤ gates + queries * h ∧
      ∀ H pk x memory, M.run H (pk ⧺ x) memory = f H pk x

end Params

structure QuantumLevel.Facts (L : QuantumLevel) : Prop where
  key_density : ∀ e,
    L.params.keyVectors.mass e ≤ 1011 / 1000 * (L.params.uniformVectors L.params.ℓA).mass e
  rejection : L.params.keyVectors.pr (¬ Slots.PassesOverlapTest L.params.overlap ·) ≤ 1 / 2 ^ 384
  slot_vectors : Close (1 / 2 ^ 340) L.params.slotVectors (L.params.uniformVectors L.params.slots)
  failures : L.params.WorstMessageRarelyFails (2 ^ 9 / 2 ^ L.lam)
  encrypt_circuit : L.params.HasHashCircuit (8 * L.d) (L.d / 980) Params.encrypt
  preKey_circuit : L.params.HasHashCircuit (2 ^ 22) (2 ^ 13 + 1) Params.preKey

end ShannonKEM.KEM
