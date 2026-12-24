import Shared.Probability.Basic
import Shared.Probability.Divergence.KullbackLeibler
import Shared.LinearAlgebra.Estimates

/-!
# Lying as seldom as possible

Eve receives a uniform answer and needs one with distribution `ν`. She keeps the true answer if `ν` favours it, and
otherwise replaces it just often enough. A bias of `β` costs about `β²` nats, which is the content of `ex_lie_le`.
-/

noncomputable section
namespace MerkleKeySize
open Real
open scoped Classical

variable {R : Type} [Finite R] [Nonempty R] (ν : Law R)

/-- The density `ν(y) / u(y)` of `ν` with respect to the uniform distribution. -/
def density (y : R) : ℝ := ν.mass y / (unif R).mass y

/-- The statistical distance of `ν` from uniform. -/
def bias : ℝ := (unif R).ex fun y => (density ν y - 1)⁺

/-- The distribution proportional to `(ν - u)⁺`. It is not used if `ν` is uniform. -/
def excess : Law R :=
  if h : 0 < bias ν then
    (unif R).tilt (fun y => (density ν y - 1)⁺ / bias ν) (fun _ => div_nonneg (posPart_nonneg _) h.le)
      (by rw [Law.ex_div_const]; exact div_self h.ne')
  else ν

/-- Eve's answer when the true one is `y`. -/
def steer (y : R) : Law R := do
  let keep ← coin (min 1 (density ν y))
  if keep then return y else excess ν

theorem ex_density_mul (φ : R → ℝ) : ((unif R).ex fun y => density ν y * φ y) = ν.ex φ :=
  Law.ex_ratio_mul (Law.support_subset_support_unif ν) φ

theorem bias_mul_ex_excess (φ : R → ℝ) :
    bias ν * (excess ν).ex φ = (unif R).ex fun y => (density ν y - 1)⁺ * φ y := by
  rw [excess]
  split_ifs with h
  · simp only [Law.ex_tilt, div_mul_eq_mul_div, Law.ex_div_const]
    exact mul_div_cancel₀ _ h.ne'
  · have zero : bias ν = 0 := le_antisymm (not_lt.1 h) (Law.ex_nonneg _ _ fun _ => posPart_nonneg _)
    have flat y : (density ν y - 1)⁺ = 0 :=
      (Law.ex_eq_zero_iff _ fun _ => posPart_nonneg _).1 zero y (mem_support_unif y)
    simp only [zero, flat, zero_mul, Law.ex_const]

theorem ex_steer (y : R) (φ : R → ℝ) :
    (steer ν y).ex φ = min 1 (density ν y) * φ y + (1 - min 1 (density ν y)) * (excess ν).ex φ :=
  ex_coin (le_min zero_le_one (div_nonneg (ν.mass_nonneg y) (Law.mass_nonneg _ y))) (min_le_left _ _) _

/-- Eve replaces the answer with probability equal to the bias. -/
theorem ex_replace : ((unif R).ex fun y => 1 - min 1 (density ν y)) = bias ν := by
  have split y : 1 - min 1 (density ν y) = (density ν y - 1)⁺ + (1 - density ν y * 1) := by grind [posPart_def]
  simp only [split, Law.ex_add, Law.ex_sub, ex_density_mul, Law.ex_const, sub_self, add_zero, bias]

/-- Eve's answer has distribution `ν`. -/
theorem unif_bind_steer : (unif R).bind (steer ν) = ν := by
  refine Law.ext' fun φ => ?_
  simp only [Law.ex_bind, ex_steer]
  rw [Law.ex_add, Law.ex_mul_const, ex_replace, bias_mul_ex_excess, ← Law.ex_add, ← ex_density_mul ν]
  refine Law.ex_congr _ fun y => ?_
  rw [← add_mul, show min 1 (density ν y) + (density ν y - 1)⁺ = density ν y by grind [posPart_def]]

/-- With `w = (1 - 1/d)⁺`, this is `w p ≤ w²/2 + p²/2` together with `w²/2 ≤ log d + 1/d - 1`. -/
private theorem pointwise {d : ℝ} (nonneg : 0 ≤ d) (p : ℝ) : (d - 1)⁺ * p ≤ d * log d + (1 - d * 1) + d * (p ^ 2 / 2) := by
  rcases le_total d 1 with small | large
  · rw [posPart_eq_zero.2 (by linarith)]
    linarith [self_sub_one_le_mul_log nonneg, mul_nonneg nonneg (sq_nonneg p)]
  · have pos : 0 < d := by linarith
    have := log_one_sub_le_neg_sub_sq_div_two (x := 1 - d⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ large))
      (by linarith [inv_pos.2 pos])
    rw [sub_sub_cancel, log_inv] at this
    have inv : d * d⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
    have key : (1 - d⁻¹) * p ≤ log d - (1 - d⁻¹) + p ^ 2 / 2 := by linarith [sq_nonneg (1 - d⁻¹ - p)]
    rw [posPart_eq_self.2 (by linarith)]
    linarith [mul_le_mul_of_nonneg_left key pos.le, congrArg (· * p) inv]

/-- **The price of a lie.** If it costs `p y'` to answer `y'` falsely, then the mean cost is at most `KL(ν ‖ u) + E p² / 2`. -/
theorem ex_lie_le {p : R → ℝ} (nonneg : ∀ y, 0 ≤ p y) :
    ((unif R).ex fun y => (steer ν y).ex fun y' => if y' = y then 0 else p y') ≤
      klDiv ν (unif R) + ν.ex fun y => p y ^ 2 / 2 :=
  calc ((unif R).ex fun y => (steer ν y).ex fun y' => if y' = y then 0 else p y')
      ≤ (unif R).ex fun y => (1 - min 1 (density ν y)) * (excess ν).ex p := by
        refine Law.ex_mono _ fun y => ?_
        rw [ex_steer, ite_eq_left rfl, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (Law.ex_mono _ fun y' => by split_ifs <;> simp [nonneg])
          (sub_nonneg.2 (min_le_left _ _))
    _ = (unif R).ex fun y => (density ν y - 1)⁺ * p y := by rw [Law.ex_mul_const, ex_replace, bias_mul_ex_excess]
    _ ≤ (unif R).ex fun y => density ν y * log (density ν y) + (1 - density ν y * 1) + density ν y * (p y ^ 2 / 2) :=
        Law.ex_mono _ fun y => pointwise (div_nonneg (ν.mass_nonneg y) (Law.mass_nonneg _ y)) _
    _ = _ := by
        simp only [Law.ex_add, Law.ex_sub, ex_density_mul, Law.ex_const, sub_self, add_zero]
        rfl

end MerkleKeySize
