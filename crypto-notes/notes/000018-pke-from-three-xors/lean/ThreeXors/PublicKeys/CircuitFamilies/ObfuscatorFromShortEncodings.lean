import ThreeXors.PublicKeys.CircuitFamilies.LocalEncodingsOfCircuits
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscatorFromLocalEncodings

/-! # The compressing obfuscator as a circuit

Proposition 14.6 without its claim on running time (`exists_compressing_obfuscator_circuit`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Obf

open Pke.Keys

/-- **A form of Proposition 14.6.** A compression scheme and a generator with small branching programs give an
obfuscator with error 1/4 and size M = Y (Z₀ + 2^m Z₁ + 1). Here 2^m is the number of slices and `Y` is a power of the
small parameters. -/
theorem exists_compressing_obfuscator_circuit : ∃ k, ∀ {Ω K K' A R T : Type} [Bits Ω] [AddCommGroup Ω] [LinearBits Ω]
    [Finite Ω] [Bits K] [AddCommGroup K] [LinearBits K] [Finite K] [Bits K'] [AddCommGroup K'] [LinearBits K']
    [Finite K'] [Bits A] [Bits R] [AddCommGroup R] [LinearBits R] [Finite R] [Bits T] [AddCommGroup T] [LinearBits T]
    {m n₁ n₂ l s n c D Z₀ Z₁ Z₂ S S' Y M : ℕ} {ε ν : ℝ} (X : SeededTexts (V n₁) (V n₂) Ω K K' A R T)
    {G : V n → V n × F2}, X.Correct D ν → X.Secure S ε → X.Sized Z₀ Z₁ Z₂ → ShallowStep n c S ε G → 0 < D →
    l = m + (n₁ + n₂) → Y = (l + s + n + c + D + 2) ^ k → Y * ν ≤ 1 → M = Y * (Z₀ + 2 ^ m * Z₁ + 1) → S' + M ≤ S →
    ∃ (r b : ℕ) (O : Obf l s r b), O.Errs (1 / 4) ∧ O.Hides S' (Y * 2 ^ l * ε) ∧ O.Sized M (Y * Z₂ + M) := by
  obtain ⟨v, wires⟩ := exists_local_encoding_of_circuit
  obtain ⟨k, obf⟩ := exists_obf_of_hasWires v
  refine ⟨k, fun {Ω K K' A R T} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m n₁ n₂ l s n c D Z₀ Z₁ Z₂ S S' Y M ε ν X G
    correct secure sized step => ?_⟩
  exact obf X correct secure sized fun circ hZ _ => wires circ step hZ

end Pke.Obf
