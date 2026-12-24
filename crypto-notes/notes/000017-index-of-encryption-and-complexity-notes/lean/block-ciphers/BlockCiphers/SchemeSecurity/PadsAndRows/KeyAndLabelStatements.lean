import BlockCiphers.SchemeSecurity.HintProblem.QuasipolynomialHintHardness
import ThreeXors.Background.Circuits.LayersWithPublicCoefficients
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem
import Foundations.Bridge.PolySize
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

/-! Three propositions concern a subexponentially secure pseudorandom function in NC¹. With polynomially long keys
it has polynomial-size branching programs and security 2^(n^j) (`KeyStatement`). If hints are hard, some hard hint
problem of size 2^(n^y) has labels computed by such programs (`LabelStatement`), and both function and labels have
layered circuits of logarithmic depth (`CircuitStatement`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys Pke.BiasedNoise

/-- With polynomially long keys the function has polynomial-size programs and security `2 ^ n ^ j`, both at
all points and at uniform points. -/
def KeyStatement : Prop :=
  ∀ F : Notions.Family, InNC1 F → SubexponentiallySecure F → ∀ j, ∃ a₀, ∀ a, ∃ c, ∀ᶠ n : ℕ in atTop, ∀ l,
    n ^ a₀ ≤ l → l ≤ n ^ a → HasProg (fun p : V l × V l => curryFamily F l p.1 p.2) (n ^ c) ∧
      Pseudorandom (2 ^ n ^ j) (1 / 2 ^ n ^ j) (curryFamily F l) ∧
      WeakPRF (curryFamily F l) (2 ^ n ^ j) (2 ^ n ^ j) (1 / 2 ^ n ^ j)

/-- There is a planted problem of size `2 ^ n ^ y` with labels computed by polynomial-size programs. -/
def LabelStatement : Prop :=
  ∀ (F : Notions.Family) (β γ y : ℝ), InNC1 F → SubexponentiallySecure F → HintsHard γ → 1 < γ → 0 < y →
    β < γ * y → ∃ a₀, ∀ a, ∃ c, ∀ᶠ n : ℕ in atTop, ∀ l, n ^ a₀ ≤ l → l ≤ n ^ a →
      ∃ (r v : ℕ) (φ : V r × V v → Fin v → V l) (v₀ : Fin v), r + v ≤ 2 ^ ⌊(n : ℝ) ^ y⌋₊ ∧ HasProgs φ (n ^ c) ∧
        ¬Solved φ v₀ (level β n) (1 / level β n)

/-- One layered circuit outputs the function `F` with `κ`-bit keys; a second layered circuit, with labels
holding `R` keys, has a planted problem that is not solved. Each circuit has depth `O(log n)`. -/
def CircuitStatement : Prop :=
  ∀ (F : Notions.Family) (β γ y : ℝ) (j R : ℕ), InNC1 F → SubexponentiallySecure F → HintsHard γ → 1 < γ → 0 < y →
    β < γ * y → ∃ a₀, ∀ a, ∃ c, ∀ᶠ n : ℕ in atTop, ∀ κ, n ^ a₀ ≤ κ → κ ≤ n ^ a →
      ∃ (r v w₀ w₁ e₀ d : ℕ) (labels : Layered (Fin r) (Fin v) (Fin w₀)) (out : Fin v → Fin R × Fin κ → Fin w₀)
        (v₀ : Fin v) (pad : Layered (Fin κ) (Fin κ) (Fin w₁)) (top : Fin w₁),
        κ + κ + r + v + w₀ + w₁ ≤ 2 ^ ⌊(n : ℝ) ^ y⌋₊ ∧ κ + κ + w₁ ≤ n ^ c ∧ 2 ≤ e₀ ∧ 2 ≤ d ∧ e₀ + d ≤ c * n.log2 ∧
        (∀ k x, pad.val x k d top = curryFamily F κ k x) ∧
        HasCirc (fun p : V κ × V κ => curryFamily F κ p.1 p.2) (n ^ c) ∧
        WeakPRF (curryFamily F κ) (2 ^ n ^ j) (2 ^ n ^ j) (1 / 2 ^ n ^ j) ∧
        ¬Solved (fun (p : V r × V v) i o => labels.val p.1 p.2 e₀ (out i o)) v₀ (level β n) (1 / level β n)

end Pke.IndependentFactors
