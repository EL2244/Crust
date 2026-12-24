import OneHardCode.Definitions
import Shared.Cryptography.Definitions.Encryption

/-! # The results of the introduction, and the general form of Part II -/

noncomputable section
namespace OneHardCode
open Cryptography Filter

/-- **Theorem 1.1.** One very hard code makes random codes hard. -/
def OneHardCodeSuffices : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → VeryHardCodeExists a → RandomCodesAreHard

/-- **Structured codes** often exist only at special lengths. It is enough that every interval `[N, BN]` contains one. -/
def SomeLengthsSuffice : Prop :=
  ∀ (a c c' : ℝ) (B : ℕ), 0 < a → a < 1 → 0 < c →
    (∀ᶠ N in atTop, ∃ N', N ≤ N' ∧ N' ≤ B * N ∧ VeryHardCodeOfLength a c c' N') → RandomCodesAreHard

/-- **Fewer errors.** If `Nᵃ` errors are exponentially hard to find in a random code of rate 1/2, then any number of errors
from `n ^ δ` to `n / 2` is polynomially hard to find, however small `δ` is. Above about `0.11 n` errors the syndrome no longer
determines them, and the conclusion holds for circuits of any size. -/
def FewerErrors : Prop :=
  ∀ a c : ℝ, 0 < a → a < 1 → 0 < c →
    (∀ᶠ N : ℕ in atTop, WithBitsOfSecurity (c * (N : ℝ) ^ a) (RandomCodeIsHard N (N / 2) ⌈(N : ℝ) ^ a⌉₊)) →
    RandomCodesAreHard ∧ ∀ δ : ℝ, 0 < δ →
      Polynomially fun n S ε => ∀ t : ℕ, (n : ℝ) ^ δ ≤ t → t ≤ n / 2 → RandomCodeIsHard n (n / 2) t S ε

/-- **Theorem 1.2.** If every decoder of exponential size fails noticeably on some code of linear distance, then there is a
very hard code, and so random codes are hard. -/
def WorstCaseCodeSuffices : Prop :=
  ∀ a γ c C : ℝ, 0 < a → a < 1 → 0 < γ → 0 < c →
    (∀ᶠ N : ℕ in atTop,
      WorstCaseCodeIsHard N (γ * N) ((N : ℝ) ^ (a - 1)) ⌊(2 : ℝ) ^ (c * (N : ℝ) ^ a)⌋₊ ((N : ℝ) ^ (-C))) →
    VeryHardCodeExists a ∧ RandomCodesAreHard

/-- The conclusion reaches the few errors that Alekhnovich's scheme needs. So one very hard code gives **public-key encryption.** -/
def EncryptionFromOneHardCode : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → VeryHardCodeExists a → EncryptionExists Polynomially

/-- **Theorem 7.3,** the general form that the paper proves, with the special lengths of Lemma 19.1. The errors may depend on the
matrix, as long as they can be sampled from public information. -/
def SampledErrorsSuffice : Prop :=
  ∀ (a c c' : ℝ) (c₀ B : ℕ), 0 < a → a < 1 → 0 < c →
    (∀ᶠ N in atTop, ∃ N', N ≤ N' ∧ N' ≤ B * N ∧ SampledCodeOfLength a c c' c₀ N') → RandomCodesAreHard

end OneHardCode
