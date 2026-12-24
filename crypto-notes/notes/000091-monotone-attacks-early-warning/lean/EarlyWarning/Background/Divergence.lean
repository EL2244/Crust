import Shared.Probability.Divergence.ChiSquared

/-!
# The divergence in Definition 5.8

The formula in part (iii) of the definition is the Kullback–Leibler divergence, in bits, of a weighted distribution from the
unweighted one.
-/

noncomputable section
namespace EarlyWarning
open Real

variable {α : Type} (μ : Law α) {w : α → ℝ}

/-- The formula of Definition 5.8(iii), for the weights `w`. -/
def divergence (w : α → ℝ) : ℝ := μ.ex fun x => w x / μ.ex w * logb 2 (w x / μ.ex w)

variable (nonneg : ∀ x, 0 ≤ w x) (pos : 0 < μ.ex w)

/-- The distribution `μ`, weighted by `w`. The paper writes `E*` for its means. -/
def weighted : Law α := μ.tilt (w · / μ.ex w) (fun x => div_nonneg (nonneg x) pos.le) (by rw [Law.ex_div_const, div_self pos.ne'])

theorem ex_weighted (φ : α → ℝ) : (weighted μ nonneg pos).ex φ = (μ.ex fun x => w x * φ x) / μ.ex w := by
  simp only [weighted, Law.ex_tilt, div_mul_eq_mul_div, Law.ex_div_const]

theorem divergence_eq_klDiv : divergence μ w = klDiv (weighted μ nonneg pos) μ / log 2 := by
  simp only [weighted, klDiv_tilt, divergence, logb, ← mul_div_assoc, Law.ex_div_const]

theorem ex_weighted_logb : ((weighted μ nonneg pos).ex fun x => logb 2 (w x)) = logb 2 (μ.ex w) + divergence μ w := by
  rw [← (weighted μ nonneg pos).ex_const (logb 2 (μ.ex w)), weighted, Law.ex_tilt, Law.ex_tilt, divergence, ← Law.ex_add]
  refine μ.ex_congr fun x => ?_
  by_cases zero : w x = 0
  · simp [zero]
  · rw [logb_div zero pos.ne', ← mul_add, add_sub_cancel]

include nonneg pos in
/-- In nats, the divergence is at most the `χ²` divergence, which is the relative variance of the weights. -/
theorem divergence_le_variance : divergence μ w ≤ μ.variance w / μ.ex w ^ 2 / log 2 := by
  have mass (x) : (weighted μ nonneg pos).mass x = μ.mass x * (w x / μ.ex w) := Law.mass_tilt ..
  have variance : chiSq (weighted μ nonneg pos) μ = μ.variance w / μ.ex w ^ 2 := by
    rw [Law.variance, ← Law.ex_div_const]
    exact μ.ex_congr_support fun x hx => by rw [mass, mul_div_cancel_left₀ _ (Law.mass_pos hx).ne', div_sub_one pos.ne', div_pow]
  grw [divergence_eq_klDiv μ nonneg pos, ← variance,
    klDiv_le_chiSq fun x hx => Law.mem_support.2 (left_ne_zero_of_mul (mass x ▸ Law.mem_support.1 hx))]

end EarlyWarning
