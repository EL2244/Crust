import Mathlib

/-! # Rates of growth

The notations `f =O[atTop] g`, `f =o[atTop] g`, `f =Θ[atTop] g` and `∀ᶠ n in atTop, P n` ("for all large `n`") are
Mathlib's. -/

open Filter

namespace Shared

/-- `f(n) ≤ poly(n)`. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, f n ≤ n ^ c + c

/-- `f(n) ≤ poly(log n)`. -/
def PolylogBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, f n ≤ Nat.log 2 n ^ c + c

/-- `f(n) ≤ 2 ^ poly(log n)`. -/
def QuasiPolyBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ n, f n ≤ 2 ^ (Nat.log 2 n ^ c + c)

/-- `f(n) = n ^ ω(1)`: every power of `n` is exceeded for all large `n`, and not merely infinitely often. -/
def Superpolynomial (f : ℕ → ℕ) : Prop := ∀ c : ℕ, ∀ᶠ n in atTop, n ^ c ≤ f n

/-- `f(n) ≤ n ^ (α + o(1))`. -/
def ExponentAtMost (f : ℕ → ℕ) (α : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ (α + δ)

/-- `f(n) ≥ n ^ (α - o(1))`. -/
def ExponentAtLeast (f : ℕ → ℕ) (α : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (α - δ) ≤ (f n : ℝ)

end Shared
