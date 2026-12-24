import ThreeXors.Compression.Decoding.SeededCompressionSchemes

/-! # The conclusion of Theorem 13.8

`HasTexts` says that correct and secure compression schemes of given sizes exist. It is what the construction of
obfuscators as families of circuits takes from a noise system. The file also shows that the parameters of correctness
can be weakened. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

/-- A correct scheme is also correct for a smaller fraction of good points and a larger error. -/
theorem Pke.Keys.SeededTexts.Correct.mono {W I Ω K K' A R T : Type} [Finite W] [Finite I] [Zero Ω] [Finite K]
    [Nonempty K] [Finite K'] [Nonempty K'] [Finite R] [Nonempty R] [Nonempty W] [Nonempty I]
    {X : SeededTexts W I Ω K K' A R T} {D D' : ℕ} {ν ν' : ℝ} (h : X.Correct D ν) (pos : 0 < D) (hD : D ≤ D')
    (hν : ν ≤ ν') : X.Correct D' ν' :=
  have : (1 : ℝ) / D' ≤ 1 / D := one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 hD)
  ⟨h.zero, fun k k' P x good => (h.read k k' P x good).trans hν, this.trans h.good, fun i => this.trans (h.columns i)⟩

namespace Pke.Obf

open Pke.Keys

/-- For some tables with 2^N ≤ 2^a entries, there are secure compression schemes with compression exponent `ℓ`. For each
`b` there is one with the error of a majority of 2^b − 1 encodings, in which making a compressed encoding costs at most
2^(p + b + u) times 2^(N − ℓ). The number `p` measures the bias and the density, and `u` is a constant. -/
def HasTexts (u p a ℓ S : ℕ) (ε : ℝ) : Prop :=
  ∃ N cells, N ≤ a ∧ 0 < cells ∧ cells * 2 ^ ℓ ≤ 2 ^ N ∧ ∀ b S' Z₀, Z₀ = (2 ^ (p + b + 1) * 2 ^ a) ^ u → S' + Z₀ ≤ S →
    ∃ (n₁ n₂ r r' : ℕ) (Ω A R T : Type) (_ : Bits Ω) (_ : AddCommGroup Ω) (_ : LinearBits Ω) (_ : Finite Ω) (_ : Bits A)
      (_ : Bits R) (_ : AddCommGroup R) (_ : LinearBits R) (_ : Finite R) (_ : Bits T) (_ : AddCommGroup T)
      (_ : LinearBits T) (X : SeededTexts (V n₁) (V n₂) Ω (V r) (V r') A R T),
      n₁ + n₂ = N ∧ X.Correct (2 ^ (p + 1)) ((1 - (1 / 2 ^ (2 * p + 25)) ^ 2) ^ (2 ^ b - 1)) ∧
        X.Secure S' (Z₀ * ε) ∧ X.Sized Z₀ (2 ^ (p + b + u) * cells) Z₀

/-- The factor saved is at most the bound on the length of the table. -/
theorem HasTexts.saving_le {u p a ℓ S : ℕ} {ε : ℝ} (h : HasTexts u p a ℓ S ε) : 2 ^ ℓ ≤ 2 ^ a :=
  let ⟨_, _, card, pos, saving, _⟩ := h
  ((Nat.le_mul_of_pos_left _ pos).trans saving).trans (Nat.pow_le_pow_right two_pos card)

end Pke.Obf
