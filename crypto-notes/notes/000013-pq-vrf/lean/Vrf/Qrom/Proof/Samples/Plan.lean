import Vrf.Qrom.Statement.Samples
/-! # Samples: the inequality between quadratic forms that carries the proof -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Common Quantum
open scoped ENNReal
/-- In linear form: the true oracle's mean is at most the simulator's, up to the errors of `2 n` tests. -/
def Forms : Prop := Each fun {_ G X Y α RG} _ _ B a _ _ _ _ _ n => ∀ (ν : PMF Y) (m r : ℕ) b i (σ : Type)
  (h : (x : G) → σ → PMF (RG x × σ)) (φ : α × σ → ℝ≥0∞) (u : σ) (t : ℝ), n + 2 * n * m ≤ r → (∀ y, φ y ≤ 1) → 0 < t →
  ∑ O, iid X ν O * ((B.tree i).fixSide O).form h (value h) φ B.start u ≤
    .ofReal (1 + t) * ∑ s, iid (Fin r) ν s * ((simulator B n m r b).tree (i, s)).form h (value h) φ (simulator B n m r b).start u +
      .ofReal ((1 + 1 / t) * (2 * √2 * n / (m + 1)) ^ 2)
end Vrf.Qrom.Samples
