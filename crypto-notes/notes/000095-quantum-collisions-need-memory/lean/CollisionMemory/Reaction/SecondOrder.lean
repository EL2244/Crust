import CollisionMemory.Reaction.Effect
import CollisionMemory.Dial.Coefficients

/-!
# The effect of a collision is the coefficient of `θ²`

This is the first half of Lemma 6.17(b). At the setting `θ`, two positions share a cluster with probability of order `θ²`.
So the coefficient of `θ²` in the probability of accepting is the effect of one such cluster, summed over the pairs. As
that probability is quadratic in the state, the coefficient is at most `2‖G₂‖ + ‖G₁‖²`.
-/

noncomputable section
namespace CollisionMemory.Reaction
open Finset Shared.Quantum ComplexConjugate

/-- The expansion `c_θ = c₀ + θ² E σ² / 2 + …` of the paper, in the variable `t = θ²`. -/
theorem hasDerivAt_expSlope (s : ℂ) : HasDerivAt (expSlope · s) (s ^ 2 / 2) 0 := by
  have cancel (t : ℂ) : t * expSlope t s = -1 + Complex.exp (s * t) := by
    by_cases zero : t = 0 <;> simp [expSlope, zero, mul_div_cancel₀, mul_comm s, neg_add_eq_sub]
  refine (DifferentiableAt.hasDerivAt (Differentiable.differentiableAt (by fun_prop))).congr_deriv ?_
  simpa [taylorCoeff, cancel, iteratedDeriv_const_add, iteratedDeriv_cexp_const_mul] using
    (taylorCoeff_pow_mul (f := (expSlope · s)) (by fun_prop) 1 1).symm

theorem taylorCoeff_two_comp_sq {f : ℂ → ℂ} (hf : Entire f) : taylorCoeff 2 (f ∘ (· ^ 2)) = deriv f 0 := by
  rw [taylorCoeff, iteratedDeriv_comp_two (hf.of_le le_top).contDiffAt (by fun_prop)]
  simp

theorem taylorCoeff_two_exp {Γ : Type} [Fintype Γ] (ν σ : Γ → ℂ) :
    taylorCoeff 2 (fun θ => Complex.exp (∑ y, ν y * expSlope (θ ^ 2) (σ y))) =
      Complex.exp (∑ y, ν y * σ y) * ∑ y, ν y * (σ y ^ 2 / 2) := by
  refine (taylorCoeff_two_comp_sq (f := fun t => Complex.exp (∑ y, ν y * expSlope t (σ y))) (by fun_prop)).trans ?_
  simpa only [expSlope_zero_left] using
    (HasDerivAt.fun_sum (u := univ) fun y _ => (hasDerivAt_expSlope (σ y)).const_mul (ν y)).cexp.deriv

variable {X Γ E : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype E] (c : Clusters Γ)

/-- The linear map `clusterEffect`, for complex functions. -/
def complexEffect : ((X → Γ) → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ p : X × X, ∑ y, c.rate y * ((∑ g, joinDifference p y v g) / Fintype.card (X → Γ))
  map_add' v w := by
    simp only [sum_div, mul_sum, ← sum_add_distrib, joinDifference, Pi.add_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  map_smul' z v := by
    simp only [RingHom.id_apply, smul_eq_mul, sum_div, mul_sum, joinDifference, Pi.smul_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The claim for a product of two characters. -/
theorem taylorCoeff_pairKernel (a' a : X → Γ) :
    taylorCoeff 2 (fun θ => c.pairKernel θ θ a' a) = complexEffect c (character (a' ⊓ a)) / 2 := by
  have diagonal (θ : ℂ) (A' A : Finset X) : pairExponent θ θ A' A = expSlope (θ ^ 2) (-(A' ∪ A).card) := by
    have count : -((A' ∪ A).card : ℂ) = -A'.card + -A.card + (A' ∩ A).card := by
      have := congrArg (Nat.cast (R := ℂ)) (card_union_add_card_inter A' A)
      simp only [Nat.cast_add] at this
      linear_combination -this
    have square (n : ℂ) : θ * -(θ * n) = θ ^ 2 * -n := by ring
    by_cases zero : θ = 0
    · simp [count, zero, pairExponent, meanExponent, link, mixedSlope, expSlope]
    · simp only [count, pairExponent, meanExponent, link, mixedSlope, expSlope, square, ← sq, ite_eq_right zero,
        ite_eq_right (pow_ne_zero 2 zero), mul_add, Complex.exp_add]
      field_simp
      ring
  simp only [Clusters.pairKernel, diagonal, ← exposed_inf]
  generalize a' ⊓ a = b
  have single : hat (character b) = fun a => if a = b then 1 else 0 := hat_eq fun g => by simp
  have eigen (p : X × X) (y : Γ) (g : X → Γ) : joinDifference p y (character b) g = both (exposed b y) p * character b g := by
    rw [← sum_hat_mul (joinDifference p y (character b))]
    simp [hat_joinDifference, single]
  have pairs (A : Finset X) : ∑ p, both A p = A.card * A.card := by
    have count : ∑ j, (if j ∈ A then (1 : ℂ) else 0) = A.card := by simp
    rw [← count, sum_mul_sum, Fintype.sum_prod_type]
    simp only [both]
  rw [taylorCoeff_const_mul, taylorCoeff_two_exp, ← mul_assoc, c.prior_mul_exp]
  simp only [complexEffect, LinearMap.coe_mk, AddHom.coe_mk, eigen, ← mul_sum, mul_div_assoc]
  generalize (∑ g, character b g) / Fintype.card (X → Γ) = mean
  rw [sum_comm, mul_sum, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, ← sum_mul, pairs]
  ring

theorem taylorCoeff_pair (v g : (X → Γ) → ℂ) :
    taylorCoeff 2 (fun θ => (c.dial X).pair θ θ v g) = complexEffect c (v * g) / 2 := by
  have expand : v * g = ∑ a : (X → Γ) × (X → Γ), (hat v a.1 * hat g a.2) • character (a.1 ⊓ a.2) := by
    ext f
    rw [Pi.mul_apply, ← sum_hat_mul v f, ← sum_hat_mul g f, sum_mul_sum, Finset.sum_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    simp only [← character_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  simp only [c.pair_eq, ← Fintype.sum_prod_type']
  rw [taylorCoeff_sum univ fun a => by simp only [Clusters.pairKernel, pairExponent, meanExponent, link, mixedSlope]; fun_prop]
  simp only [taylorCoeff_const_mul, taylorCoeff_pairKernel, expand, map_sum, sum_div, map_smul, smul_eq_mul, mul_div_assoc]

/-- **The effect of a collision is bounded by the first two coefficients of the state.** -/
theorem abs_clusterEffect_le {G : (X → Γ) → Ket E} (unit : ∀ g, IsState (G g)) (event : E → Prop) :
    |clusterEffect c fun g => outcomeProb (G g) event| ≤ 2 * (2 * (c.dial X).coeffNorm G 2 + (c.dial X).coeffNorm G 1 ^ 2) := by
  classical
  have bound := (c.dial X).norm_taylorCoeff_two_le unit (univ.filter event)
  have born : ∑ e ∈ univ.filter event, (star fun g => G g e) * (fun g => G g e) = fun g => (outcomeProb (G g) event : ℂ) := by
    ext g
    rw [outcomeProb_eq, ← sum_filter, Finset.sum_apply, Complex.ofReal_sum]
    exact sum_congr rfl fun e _ => (Complex.conj_mul' _).trans (Complex.ofReal_pow _ _).symm
  have real (a : (X → Γ) → ℝ) : complexEffect c (fun g => (a g : ℂ)) = clusterEffect c a := by
    simp only [complexEffect, LinearMap.coe_mk, AddHom.coe_mk, clusterEffect, ex_unif, joinDifference, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [taylorCoeff_sum _ fun e => ((c.dial X).entire_pair _ _).diagonal] at bound
  simp only [taylorCoeff_pair, ← sum_div] at bound
  rw [← map_sum, born, real, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two] at bound
  linarith

end CollisionMemory.Reaction
