import Shared.Probability.Basic
/-!
# What one size of batch shows

A batch is wasted on a large change, which a few runs would show. So a solver with one size of batch
limits only the part of a change that lies between two thresholds.
-/
namespace ShannonKEM.KEM.Solver

/-- On average over `φ`, the rate `p φ` is not far above `a`, counting only the part of the rise between
`τ` and `x`. For single runs take `η = waste = 0` and `x = 1`. The best threshold is then near
`√(u a (1 - a))`, and the whole rise is about twice that. -/
def RisesLittle {Φ : Type} (u : ℝ) (batch : ℕ) (a : ℝ) (μ : Law Φ) (p : Φ → ℝ) : Prop :=
  ∀ τ x η waste : ℝ, 0 < τ → u * (a * (1 - a) + 2 * (1 - a) * τ) ≤ τ ^ 2 → 0 ≤ η → 0 ≤ waste →
    (batch - 1) * x ≤ η * waste → μ.ex (fun φ => max (min (p φ - a) x - τ) 0) ≤
      u * (1 + η) * (a * (1 - a) / τ + 2 * (1 - a) + 2 * waste)

end ShannonKEM.KEM.Solver
