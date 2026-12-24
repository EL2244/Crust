import UnconditionalEncryption.Definitions
import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.Definitions.PolyTime

/-!
# What is proved

None of these statements has a hypothesis. Numbers are given to a Turing machine in unary, so `PolyTime S` says that one
machine writes down the circuits of `S n` in time polynomial in `n`. The statements about the paper's own scheme,
and the attacks on it, are in the folder `Statements`.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Filter Real

/-- **Theorem 1.1.** For some `c > 0` and all large `n`, there is a public-key encryption scheme that takes `n` gates to
use and more than `n (log n)ᶜ` gates, Boolean or quantum, to break. -/
def MainTheorem : Prop :=
  ∃ c > (0 : ℝ), ∃ S : ∀ n : ℕ, Scheme ⌈n / logb 2 n⌉₊, PolyTime S ∧ ∀ arity, ∀ᶠ n : ℕ in atTop,
    (S n).size ≤ n ∧ (S n).PerfectlyCorrect ∧
    (S n).Secure (n * logb 2 n ^ c) (2 ^ (-(n / logb 2 n))) ∧
    (S n).QuantumSecure arity (n * logb 2 n ^ c) (2 ^ (-(n / logb 2 n)))

/-! ## The gap against the length of the message -/

/-- `P n ℓ` holds whenever the ratio `n / ℓ` of the size to the length of the message lies between a large enough constant
and `log n`. This is the paper's range `n / log n ≤ ℓ ≤ c n`, which is empty unless `n` is large. -/
def ForLargeRatios (P : ℕ → ℕ → Prop) : Prop :=
  ∃ R₀ : ℝ, ∀ n ℓ : ℕ, R₀ ≤ n / ℓ → n / ℓ ≤ logb 2 n → P n ℓ

/-- The schemes `S n ℓ` take `n` gates to use, and more than `(n / ℓ)ᶜ n` gates to break with advantage above `2⁻ˡ`. -/
structure HasGap (S : ∀ _n ℓ : ℕ, Scheme ℓ) (c : ℝ) : Prop where
  polyTime : PolyTime fun a : ℕ × ℕ => S a.1 a.2
  size_le : ForLargeRatios fun n ℓ => (S n ℓ).size ≤ n
  correct : ForLargeRatios fun n ℓ => (S n ℓ).PerfectlyCorrect
  secure : ForLargeRatios fun n ℓ => (S n ℓ).Secure ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ)
  quantumSecure : ∀ arity, ForLargeRatios fun n ℓ => (S n ℓ).QuantumSecure arity ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ)

/-- **Theorem 10.4.** The gap is a power of `n / ℓ`. In particular, every constant gap is attained with messages of
`Ω(n)` bits. -/
def Tradeoff : Prop := ∃ S, ∃ c > 0, HasGap S c

/-! ## Some lower bound is unavoidable -/

/-- **The remark of Section 1.** Take any perfectly correct schemes that are written in polynomial time. Some language in NP needs
as many gates, on inputs of `n` bits, as it takes to break the scheme of size `n`. So a growing gap, like that of Theorem 1.1,
cannot be proved without a superlinear lower bound for NP. -/
def LowerBoundIsUnavoidable : Prop :=
  ∀ (ℓ : ℕ → ℕ) (S : ∀ n, Scheme (ℓ n)), PolyTime S → ∃ L ∈ NP, ∀ n T : ℕ,
    0 < ℓ n → (S n).size ≤ n → (S n).PerfectlyCorrect → (S n).Secure T (1 / 4) → ¬InSize .binary (atLength L n) T

end UnconditionalEncryption
