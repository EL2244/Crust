import AdaptiveCoinFlipping.Value

/-!
# Tilts

A tilt changes the distribution of a message, but leaves every message at least a fraction `e^(-δ)` of its honest
probability (Section 2.1). Because `V` has anticipated every damaging message, there is always a tilt that multiplies
the probability of `a` by at most `V(ha) / V(h)`.

The paper obtains it by capping the largest ratios. We shrink all of them toward `e^(-δ)`, which gives a formula.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Real Protocol

variable {n : ℕ} {M : Type} {ε δ : ℝ} {μ : Law M}

/-- A tilt of `μ` multiplies the probability of each message `a` by `ρ a`. -/
structure Tilt (δ : ℝ) (μ : Law M) where
  ρ : M → ℝ
  le_ρ : ∀ a, exp (-δ) ≤ ρ a
  ex_ρ : μ.ex ρ = 1

theorem Tilt.ρ_pos (t : Tilt δ μ) (a : M) : 0 < t.ρ a := (exp_pos _).trans_le (t.le_ρ a)

/-- The tilted distribution. -/
def Tilt.law (t : Tilt δ μ) : Law M := μ.tilt t.ρ (fun a => (t.ρ_pos a).le) t.ex_ρ

theorem Tilt.ex_law (t : Tilt δ μ) (φ : M → ℝ) : t.law.ex φ = μ.ex fun a => t.ρ a * φ a := μ.ex_tilt _ _ _ φ

/-- Factors that are at least `e^(-δ)` and have mean at least 1 can be lowered to a tilt. -/
theorem Tilt.exists_le (hδ : 0 < δ) {r : M → ℝ} (lower : ∀ a ∈ μ.support, exp (-δ) ≤ r a) (mean : 1 ≤ μ.ex r) :
    ∃ t : Tilt δ μ, ∀ a ∈ μ.support, t.ρ a ≤ r a := by
  have shavings : 0 < 1 - exp (-δ) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hδ))
  have excess : 0 < μ.ex r - exp (-δ) := by linarith
  let θ := (1 - exp (-δ)) / (μ.ex r - exp (-δ))
  have θ_le : θ ≤ 1 := (div_le_one excess).2 (by linarith)
  -- The absolute value matters only for messages that are never sent.
  let ρ a := exp (-δ) + θ * |r a - exp (-δ)|
  have ρ_eq : ∀ a ∈ μ.support, ρ a = exp (-δ) + θ * (r a - exp (-δ)) := fun a ha => by
    simp only [ρ, abs_of_nonneg (sub_nonneg.2 (lower a ha))]
  have ex_ρ : μ.ex ρ = 1 := by
    simp only [μ.ex_congr_support ρ_eq, Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_const]
    linarith [div_mul_cancel₀ (1 - exp (-δ)) excess.ne']
  refine ⟨⟨ρ, fun a => le_add_of_nonneg_right (mul_nonneg (div_pos shavings excess).le (abs_nonneg _)), ex_ρ⟩,
    fun a ha => (ρ_eq a ha).trans_le ?_⟩
  linarith [mul_le_of_le_one_left (sub_nonneg.2 (lower a ha)) θ_le]

/-- A choice of tilt at every node `message i μ next`. -/
def Steering (n : ℕ) (M : Type) (δ : ℝ) := ∀ (_ : Fin n) (μ : Law M) (_ : M → Protocol n M), Tilt δ μ

/-- The steering follows Bayes' rule with `V` in place of the chance of heads: `ρ_h(a) ≤ V(ha) / V(h)`. -/
def Steering.Follows (τ : Steering n M δ) (V : Protocol n M → ℝ) : Prop :=
  ∀ i μ next, ∀ a ∈ μ.support, (τ i μ next).ρ a ≤ V (next a) / V (message i μ next)

/-- One can steer by the value. Each of the two terms in its definition supplies one hypothesis of `Tilt.exists_le`. -/
theorem exists_steering (hε : 0 < ε) (hδ : 0 < δ) : ∃ τ : Steering n M δ, τ.Follows (value ε δ) := by
  have at_node (i : Fin n) (μ : Law M) (next : M → Protocol n M) :
      ∃ t : Tilt δ μ, ∀ a ∈ μ.support, t.ρ a ≤ value ε δ (next a) / value ε δ (message i μ next) := by
    refine Tilt.exists_le hδ (fun a ha => ?_) ?_
    · rw [le_div_iff₀ (value_pos hε _), exp_neg, inv_mul_le_iff₀ (exp_pos δ)]
      exact value_le_penalty i μ next ha
    · rw [Law.ex_div_const, one_le_div (value_pos hε _)]
      exact value_le_ex i μ next
  choose τ hτ using at_node
  exact ⟨τ, hτ⟩

end AdaptiveCoinFlipping
