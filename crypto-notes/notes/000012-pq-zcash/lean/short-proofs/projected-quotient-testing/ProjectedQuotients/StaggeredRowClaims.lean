import ProjectedQuotients.StaggeredTestDefinitions
import PolyMultipliers.IntegerCertificates
/-! What a row of the staggered test claims. Only definitions. -/
open Finset
namespace ProjQuotientTest

/-- A row: `Q = 2^L`, `d = k - 1`, `r = ρ - 1`, low types `i ≤ I, u ≤ U` with `k + 2i + u ≤ A`,
`ε' = 2^-x₁`, `ε'' = 2^-x₂`;
`b₁, b₂, b₃` are the stated bits of `ε₁, ε_γ₁, ε_γ₂` in tenths. -/
structure RowStaggered where
  (n d L A e e' c' r ρ₁ ρ₂ I U x₁ x₂ b₁ b₂ b₃ : ℕ)

namespace RowStaggered
variable (x : RowStaggered)
def Q : ℕ := 2 ^ x.L
def low : Finset (ℕ × ℕ) := {t ∈ range (x.I + 1) ×ˢ range (x.U + 1) | x.d + 1 + 2 * t.1 + t.2 ≤ x.A}
def ν₀ : ℕ := min (x.r + 1) (x.A - x.d - x.e')
noncomputable def ε' : ℝ := 1 / 2 ^ x.x₁
noncomputable def ε'' : ℝ := 1 / 2 ^ x.x₂

/-- The hypotheses of the staggered test on the numbers. -/
def Fits : Prop := 2 * x.A ≤ x.n ∧ x.d + 1 + x.r ≤ x.A ∧ max x.r 1 < x.e ∧ 2 ≤ x.c' ∧ x.ρ₁ ≤ x.r + 1 ∧
  x.ν₀ ≤ x.ρ₂ ∧ x.ρ₂ ≤ x.r + 1

/-- The row fits, some admissible cells exist, and each error `ε` has `ε ≤ 2^(-b/10)`. `a` is the number of
generators used; the share `2 Q^(⌊e/2⌋ - e)` of non-generators is added to `ε₁`; `r₀ = c' - 1`. -/
def Holds : Prop := x.Fits ∧ ∃ cls, Sorted x.d x.A x.r x.low cls ∧
  (∀ a : ℕ, x.Q ^ x.e ≤ a + 2 * x.Q ^ (x.e / 2) →
    epsStaggered x.Q x.n x.d x.A x.r x.e x.ε' x.ε'' x.low cls a x.ρ₁ x.ν₀ x.ρ₂ + 2 * x.Q ^ (x.e / 2) / x.Q ^ x.e ≤
      (2 : ℝ) ^ (-(x.b₁ / 10 : ℝ))) ∧
  epsStaggeredA x.Q x.n x.d x.A x.r x.e x.ε' x.ε'' x.low x.ρ₁ x.ν₀ x.ρ₂ ≤ (2 : ℝ) ^ (-(x.b₂ / 10 : ℝ)) ∧
  epsStaggeredB x.Q x.n x.r x.ε' x.low (x.c' - 1) x.c' ≤ (2 : ℝ) ^ (-(x.b₃ / 10 : ℝ))
end RowStaggered
end ProjQuotientTest
