import CipherToDecoding.Cipher.Basic
import CipherToDecoding.Programs.Defs
import CipherToDecoding.Scale.Hidden

/-!
# What the reduction needs from the cipher

These are the hypotheses (Pairs) and (Seed) of Proposition 10.4. We ask for a little more than the paper does, as the
theorems supply it anyway: the block lengths are polynomial in `s`, and (Pairs) also holds above every polynomial.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Shared

/-- **(Pairs).** The cipher at one block length for each scale, with a distribution of instances under which any
feasible number of known pairs is pseudorandom given the matrices. It is dense in the instances of an ensemble. -/
structure Secure where
  cipher : ℕ → Cipher
  ensemble : ∀ s, (cipher s).Ensemble
  instances : ∀ s, Law (cipher s).Instance
  poly : PolyBounded fun s => (cipher s).n
  long : ∀ c : ℕ, ∀ᶠ s in atTop, c * s ≤ (cipher s).n
  bounded : ∃ c, ∀ s, (cipher s).Bounded c
  dense : ∃ C : ℕ, ∀ s ω, (instances s).mass ω ≤ C * (ensemble s).instances.mass ω
  hidden : ∀ (I : ℕ → Type) [∀ s, Fintype (I s)] [Few I], Hidden fun s => (instances s).bind fun ω =>
    law fun P : I s → Block (cipher s).n => (((cipher s).entries ω.2, P), fun i => (cipher s).encrypt ω (P i))

instance Secure.few_positions (E : Secure) : Few fun s => ZMod (E.cipher s).n :=
  .of_card (by simpa only [ZMod.card] using (Small.of_poly E.poly).feasible)

theorem Secure.polylog_rounds (E : Secure) : PolylogBounded fun s => (E.cipher s).rounds :=
  let ⟨c, h⟩ := E.bounded
  ((PolylogBounded.const c).mul (PolylogBounded.log E.poly.quasiPolyBounded 2)).mono fun s => (h s).rounds

instance Secure.few_rounds (E : Secure) : Few fun s => Fin (E.cipher s).rounds :=
  .fin (Small.of_poly E.polylog_rounds.polyBounded).feasible fun s => (E.cipher s).rounds_pos

/-- **(Seed).** A joint distribution of a seed of at most `s ^ ξ` bits, a public text, and a pad indexed by `I`. The pad
is pseudorandom given the text, but a small program usually reads it from the seed and the text. -/
structure Seed (ξ : ℝ) (I : ℕ → Type) [∀ s, Fintype (I s)] where
  length : ℕ → ℕ
  Text : ℕ → Type
  [bits : ∀ s, Bits (Text s)]
  [short : Short Text]
  joint : ∀ s, Law (Str (length s) × Text s × (I s → F2))
  read : ∀ s, Str (length s) × Text s → I s → F2
  length_le : ∀ᶠ s : ℕ in atTop, length s ≤ (s : ℝ) ^ ξ
  program : SmallProgram read
  hidden : Hidden fun s => (joint s).map Prod.snd
  correct : ∀ᶠ s in atTop, 1 / 2 ≤ (joint s).pr fun p => read s (p.1, p.2.1) = p.2.2

attribute [instance] Seed.bits Seed.short

/-- The hypotheses of Proposition 10.4. The masks come from a cipher of degree at most `s ^ ρ`, and the seed has at most
`s ^ ξ` bits. The product of the two must stay below `s ^ 3`, which is inequality (4.1). -/
structure Setting where
  (ρ ξ : ℝ)
  one_le_ρ : 1 ≤ ρ
  one_le_ξ : 1 ≤ ξ
  budget : ρ + ξ < 3
  masking : Secure
  degree : ∀ᶠ s : ℕ in atTop, 2 ^ (masking.cipher s).rounds ≤ (s : ℝ) ^ ρ
  seed : Seed ξ fun s => ZMod (masking.cipher s).n
  /-- The key under attack will belong to the cipher at a longer block length. -/
  longer : ∀ m, PolyBounded m → ∃ E : Secure, ∀ᶠ s in atTop, m s ≤ (E.cipher s).n

end CipherToDecoding
