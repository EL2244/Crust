import Majority.Definitions.Formulas

/-!
# Formulas with negations (Part II)
-/

namespace Majority
open Complexity Filter Real

/-- (log n)^c with c = 2 · 10⁻⁶: the factor by which the bounds exceed Khrapchenko's. -/
noncomputable def gain (n : ℕ) : ℝ := logb 2 n ^ (2 / 10 ^ 6 : ℝ)

/-- **Theorem 1.2.** A formula for majority has Ω(n² (log n)^c) leaves. -/
def FormulaBound : Prop :=
  ∃ c₀ > (0 : ℝ), ∀ n : ℕ, c₀ * n ^ 2 * gain n ≤ L (majority n)

/-! ## The two ingredients -/

/-- **Theorem 3.1.** Every formula shrinks by the factor ε p² at some rate p that is not too small, if the restricted
function may be written with parity leaves. -/
def ParityShrinkage : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
    let M : ℝ := 2 ^ ε ^ (-400000 : ℝ)
    ∀ (n : ℕ) (f : BoolFn (Fin n)), ∃ p : ℝ, 1 / M ≤ p ∧ p ≤ 1 ∧
      (randomRestriction (Fin n) p).ex (fun ρ => Lxor (restrict f ρ)) ≤ ε * p ^ 2 * L f + M

/-- **Theorem 3.2.** A monotone formula with m leaves is within 1/3 of a polynomial of degree O(√m) and weight 2^O(√m).
The formula need not be read-once. `cubePoint z` is the input z as a point with real coordinates 0 and 1. -/
def LowWeightApproximation : Prop :=
  ∀ (ι : Type) (F : DeMorganFormula ι), F.IsMonotone → ∃ a : MvPolynomial ι ℝ,
    a.totalDegree ≤ √(207 * F.size) ∧ weight a ≤ 2 ^ (55 * √F.size) ∧
    ∀ z : ι → Bool,
      let value := MvPolynomial.eval (cubePoint z) a
      0 ≤ value ∧ value ≤ 1 ∧ |value - (if F.eval z then 1 else 0)| ≤ 1 / 3

/-- **Corollary 8.3.** A function that jumps r layers from the nearer end of the cube needs Ω(r²) leaves even if they
may be parities. The paper states this for the middle layer, where it says that majority is still quadratic. -/
def QuadraticWithParityLeaves : Prop :=
  ∃ c₂ > (0 : ℝ), ∀ (n k : ℕ) (f : BoolFn (Fin n)), 1 ≤ k → k < n → JumpsAt f k →
    let r : ℕ := min k (n - k)
    c₂ * r ^ 2 ≤ Lxor f

/-! ## Other symmetric functions -/

/-- **Theorem 3.3.** A function that jumps r layers from the nearer end of the cube needs Ω(n r (log r)^c) leaves. -/
def JumpBound : Prop :=
  ∃ c₀ > (0 : ℝ), ∀ (n k : ℕ) (f : BoolFn (Fin n)), 1 ≤ k → k < n → JumpsAt f k →
    let r : ℕ := min k (n - k)
    c₀ * n * r * gain r ≤ L f

/-- **After Theorem 3.3.** The bound for majority holds for counting modulo any fixed q ≥ 3. -/
def CountingBound : Prop :=
  ∃ c₀ > (0 : ℝ), ∀ q ≥ 3, ∀ᶠ n : ℕ in atTop, c₀ * n ^ 2 * gain n ≤ L (divisible n q)

/-- **After Theorem 3.3.** It holds for all but a fraction 2^(-Ω(n)) of the symmetric functions. -/
def MostSymmetricFunctions : Prop :=
  ∃ c₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (unif (Fin (n + 1) → Bool)).pr (fun v => L (symmetricFn v) < c₀ * n ^ 2 * gain n) ≤ 2 ^ (-c₁ * n)

/-! ## How much room is left -/

/-- **Remark 14.1.** The second-lowest bit of the number of ones, which counts modulo 4, jumps at every layer, and
yet has formulas of size O(n² log² n). -/
def SecondBitIsEasy : Prop :=
  (∀ n k, JumpsAt (secondBit n) k) ∧ ∃ C : ℝ, ∀ n : ℕ, L (secondBit n) ≤ C * n ^ 2 * logb 2 n ^ 2

/-- **Remark 14.2.** For every range of rates, some function resists at all of them, up to the logarithm of the length
of the range and whatever additive term `A` is allowed. So in Theorem 3.1 the rate must depend on the function, and
log M must be Ω(1/ε). -/
def SomeFunctionResists : Prop :=
  ∃ c > (0 : ℝ), ∀ p₀ p₁ A : ℝ, 0 < p₀ → p₀ ≤ p₁ → p₁ ≤ 1 → ∃ (n : ℕ) (f : BoolFn (Fin n)), ∀ p, p₀ ≤ p → p ≤ p₁ →
    c / (1 + logb 2 (p₁ / p₀)) * p ^ 2 * L f + A < (randomRestriction (Fin n) p).ex fun ρ => Lxor (restrict f ρ)

end Majority
