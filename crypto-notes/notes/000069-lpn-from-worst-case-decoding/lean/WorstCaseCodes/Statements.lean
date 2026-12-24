import Shared.LinearAlgebra.Definitions.Growth
import WorstCaseCodes.Definitions

/-!
# What is proved

The results of *LPN from Decoding a Worst-Case Code*, in the order of the paper.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter LinearCode

/-- **Theorem 1.2.** If it is hard to decode `n ^ a` random errors in the worst self-orthogonal code of linear distance,
then LPN is hard at every rate `k ^ (-φ)` with `0 < φ < 1 - 2a`. -/
def LPNFromDecoding : Prop := ∀ a φ : ℝ, 0 < a → 0 < φ → φ < 1 - 2 * a → DecodingHard a → LPNHard φ

/-- The same reduction, read in the other direction: circuits that break LPN at such a rate give one decoder for all good
codes. -/
def BreakingLPNDecodes : Prop := ∀ a φ : ℝ, 0 < a → 0 < φ → φ < 1 - 2 * a → ¬LPNHard φ → DecodingEasy a

/-- **Footnote 1.** LPN stays hard with more noise than that, and with errors of a fixed weight. -/
def NoisierLPNHard : Prop := ∀ a φ : ℝ, 0 < a → 0 < φ → φ < 1 - 2 * a → DecodingHard a →
  ∀ (m : ℕ → ℕ) (errors : ∀ k, Law (Str (m k))), Shared.PolyBounded m →
    (∀ᶠ k : ℕ in atTop, NoiseAtLeast ((k : ℝ) ^ (-φ)) (errors k)) →
      Polynomially fun k => NoisyEquations.DecisionHard ⟨unif _, unif (Str k), errors k⟩

/-- **Alekhnovich's scheme is secure** with any such errors. For `a < 1/4` we can take `φ > 1/2`, so there may be about
`√k` errors, or as few as `2 k ^ (1 - φ)`. With many more than `√k` errors the scheme would not decrypt. -/
def AlekhnovichSecure : Prop := ∀ a φ : ℝ, 0 < a → 0 < φ → φ < 1 - 2 * a → DecodingHard a →
  ∀ errors : ∀ k, Law (Str (2 * k)), (∀ᶠ k : ℕ in atTop, NoiseAtLeast ((k : ℝ) ^ (-φ)) (errors k)) →
    Polynomially fun k => (alekhnovichScheme k (errors k)).Hides

/-- **The front page.** Anyone who can break Alekhnovich's scheme, at a noise rate between `k ^ (-0.51)` and 1/2, can
efficiently correct `n ^ 0.24` random errors in *every* good self-orthogonal code, at infinitely many even lengths `n`. -/
def BreakingAlekhnovichDecodes : Prop :=
  ∀ errors : ∀ k, Law (Str (2 * k)), (∀ᶠ k : ℕ in atTop, NoiseAtLeast ((k : ℝ) ^ (-0.51 : ℝ)) (errors k)) →
    (¬Polynomially fun k => (alekhnovichScheme k (errors k)).Hides) → DecodingEasy 0.24

/-- **The same with Alekhnovich's own parameters**, errors of the fixed weight `k ^ (1/2 - ε)`. The fewer errors the scheme has,
the fewer the decoder corrects: `n ^ a` with `a < 1/4 - ε/2`. For `a = 0.24` this asks for `ε < 0.02`. -/
def BreakingAlekhnovichAtWeightDecodes : Prop := ∀ a ε : ℝ, 0 < a → 0 < ε → a < 1 / 4 - ε / 2 →
  (¬Polynomially fun k => (alekhnovichScheme k (fixedWeight _ ⌈(k : ℝ) ^ (1 / 2 - ε)⌉₊)).Hides) → DecodingEasy a

/-- The assumption, with any exponent `a < bound`, gives public-key encryption. -/
def PublicKeysBelow (bound : ℝ) : Prop := ∀ a : ℝ, 0 < a → a < bound → DecodingHard a → EncryptionExists Polynomially

/-- **Public-key encryption for `a < 1/4`**, by the shared library's variant of Alekhnovich's scheme. -/
def PublicKeysBelowQuarter : Prop := PublicKeysBelow (1 / 4)

/-- **Public-key encryption for `a < 1/2`**, such as `a = 0.49`, by the scheme of the note `pke-from-lpn-beyond-alekhnovich`. -/
def PublicKeysBelowHalf : Prop := PublicKeysBelow (1 / 2)

/-- Public-key encryption exists unless one decoder corrects `n ^ a` random errors in all good codes. -/
def PublicKeysOrDecoder : Prop := ∀ a : ℝ, 0 < a → a < 1 / 2 → EncryptionExists Polynomially ∨ DecodingEasy a

/-- **Theorem 1.3.** Conversely, LPN at a lower noise rate implies the assumption. -/
def DecodingFromLPN : Prop := ∀ a φ : ℝ, a < 1 / 2 → 1 - a / 2 < φ → φ < 1 → LPNHard φ → DecodingHard a

/-- **The corollary of the two theorems.** LPN is hard at all these rates if and only if the assumption holds with all these
exponents. -/
def LPNIffDecoding : Prop := (∀ φ : ℝ, 0 < φ → φ < 1 → LPNHard φ) ↔ ∀ a : ℝ, 0 < a → a < 1 / 2 → DecodingHard a

/-- **Theorem 3.1.** One algorithm, which runs in polynomial time and has no advice, turns any solver for LPN with `n / 2`
unknowns and a noise rate a little above `w² / n` into a decoder for `w` random errors in every self-orthogonal code of
length `n` and nearly linear minimum distance. -/
def DecoderFromSolver : Prop := ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
  ∃ decoder : DecoderWithSolver, decoder.IsPolyTime ∧ ∀ δ > (0 : ℝ), ∃ c : ℝ,
    ∀ (n m : ℕ) (w τ ε : ℝ), 0 < n → 0 < m → c ≤ w → τ ≤ 1 / 2 → 0 < ε →
      c * w ^ (2 + γ) * Real.log (4 * m * n / ε) ≤ τ * n →
    ∀ solver : Solver (n / 2) m, ε ≤ solveProb τ solver →
    ∀ G : Matrix (Fin n) (Fin n) F2, SelfOrthogonal (ofGenerator G) → (ofGenerator G).DistanceAtLeast (n * w ^ (-γ / 3)) →
      failureProb (ofGenerator G) w (fun x => decoder.run ⟨n, m, ⌈1 / ε⌉₊, G, x⟩ solver) ≤ δ

end WorstCaseCodes
