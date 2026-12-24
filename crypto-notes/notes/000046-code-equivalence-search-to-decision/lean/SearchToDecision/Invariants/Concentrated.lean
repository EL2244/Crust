import SearchToDecision.Circuits.Threshold
import SearchToDecision.Analysis.Quantile

/-!
# Concentrated functions

A function is close to one value nearly everywhere, or else some threshold of it has a noticeable variance.
-/

noncomputable section
namespace SearchToDecision

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {f : Ω → ℝ} {τ γ : ℝ}

/-- Outside a set of measure `γ`, the function `f` is within `τ` of one value. -/
def Concentrated (τ γ : ℝ) (f : Ω → ℝ) : Prop := ∃ z, ℙ[x, τ < |f x - z|] ≤ γ

theorem exists_threshold_variance (bounded : ∀ x, |f x| ≤ 1) (τ_pos : 0 < τ) (τ_le : τ ≤ 1 / 4) (hγ : 0 ≤ γ)
    (spread : ¬Concentrated τ γ f) : ∃ a, γ / 32 ≤ Var fun x => threshold a τ (f x) := by
  have far (z) : γ < ℙ[x, τ < |f x - z|] := not_le.1 fun h => spread ⟨z, h⟩
  obtain ⟨a, few, low⟩ := exists_quantile (unif Ω) f (δ := γ / 2) (by linarith)
    (by linarith [(far 0).trans_le (Law.pr_le_one ..)])
  have high : γ / 2 ≤ ℙ[x, a + τ ≤ f x] := by
    have sides (x) (h : τ < |f x - a|) : a + τ ≤ f x ∨ f x < a := (lt_abs.1 h).imp (fun _ => by linarith) fun _ => by linarith
    linarith only [Law.pr_le_add (unif Ω) sides, far a, few]
  -- The threshold is below 1/4 on one set of measure `γ/2` and above 3/4 on another. One of the two is far from its mean.
  refine ⟨a, ?_⟩
  suffices γ / 2 ≤ (Var fun x => threshold a τ (f x)) / (1 / 4) ^ 2 by linear_combination this / 16
  rcases le_total (1 / 2) (𝔼 x, threshold a τ (f x)) with large | small
  · refine low.trans ((Law.pr_mono _ fun x hx => ?_).trans (Law.chebyshev_lower _ _ (by norm_num)))
    linarith only [threshold_le τ_pos (bounded x) hx, large, τ_le]
  · refine high.trans ((Law.pr_mono _ fun x hx => ?_).trans (Law.chebyshev_upper _ _ (by norm_num)))
    linarith only [le_threshold τ_pos (bounded x) hx, small, τ_le]

end SearchToDecision
