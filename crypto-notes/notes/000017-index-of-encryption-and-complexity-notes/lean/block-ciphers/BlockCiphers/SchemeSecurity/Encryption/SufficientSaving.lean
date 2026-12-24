import BlockCiphers.SchemeSecurity.HintProblem.QuasipolynomialHintHardness
import Foundations.Bridge.PolySize
import Foundations.Circuit.Local
import Foundations.Math.Fold
import Foundations.Math.Loss
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.PolyTime.Machine.Circuit
import Foundations.Prob.Beside
import Foundations.Prob.Hash
import Foundations.Prob.Queries
import Foundations.Prob.Stream
import Foundations.Prob.Tree
import Foundations.Prob.XorLemma

/-! The condition `Saves p ℓ` says that every constant multiple of `p n + log n` is at most the saving `ℓ n` for all
large `n`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter Notions

/-- Every multiple of `p + log n` is eventually at most the saving `ℓ`. -/
def Saves (p ℓ : ℕ → ℕ) : Prop := ∀ k, ∀ᶠ n in atTop, k * (p n + n.log2) ≤ ℓ n

/-- Hardness of parity-SAT at the exponent `σ` makes the hints hard at all exponents less than `2 σ`. -/
def HintsFromParitySat : Prop :=
  ∀ (F : Notions.Family) (σ : ℝ), 1 / 2 < σ → InNC1 F → SubexponentiallySecure F → ParitySatHard σ → ∀ γ < 2 * σ, HintsHard γ

/-- Both premises, subexponential security and hardness of the hints, follow from security at an exponent
`δ > 1 / 2`. -/
def HintsFromPRF : Prop :=
  ∀ (F : Notions.Family) (δ : ℝ), 1 / 2 < δ → InNC1 F → F.Secure δ → SubexponentiallySecure F ∧ ∀ γ < 2 * δ, HintsHard γ

end Pke.IndependentFactors
