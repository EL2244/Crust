import CollisionMemory.Clusters.Characters
import CollisionMemory.Clusters.Identities
import Shared.Probability.Basic

/-!
# The dial for collisions (Section 6.3)

At a real setting `θ ≠ 0` the input is drawn as follows. Each position starts with an independent value from a law `base`.
For each value `y` there is a Poisson number of clusters, with mean `rate y / θ²`. Each position joins each cluster with
probability `1 - exp(-θ²)`, and ends with the largest value that it has seen. So two positions share a cluster with
probability of order `θ²`, and at `θ = 0` the values are independent. The rates are chosen so that they are then uniform.

We never build this experiment. We write down its matrix elements between characters, and check that they form a dial.
-/

noncomputable section
namespace CollisionMemory
open Finset ComplexConjugate

/-- The rates of the clusters, and the law of the starting values. -/
structure Clusters (Γ : Type) [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] where
  rate : Γ → ℝ
  rate_nonneg : ∀ y, 0 ≤ rate y
  base : Law Γ
  /-- At the setting 0, the final value of a position is uniform. -/
  uniform : ∀ a, base.pr (· ≤ a) * Real.exp (-∑ y, if a < y then rate y else 0) = (unif Γ).pr (· ≤ a)

namespace Clusters
variable {X Γ : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] (c : Clusters Γ)

/-- The mean of a character at the starting values. -/
def prior (a : X → Γ) : ℝ := ∏ j, c.base.pr (· ≤ a j)

/-- `(χ'[β], χ[α])`, for the characters with the thresholds `a'` and `a`. -/
def pairKernel (β α : ℂ) (a' a : X → Γ) : ℂ :=
  c.prior (a' ⊓ a) * Complex.exp (∑ y, c.rate y * pairExponent β α (exposed a' y) (exposed a y))

/-- `(χ'[β], χ''[θ] χ[α])`, for the characters with the thresholds `a'`, `b` and `a`. -/
def tripleKernel (β θ α : ℂ) (a' b a : X → Γ) : ℂ :=
  c.prior (a' ⊓ b ⊓ a) * Complex.exp (∑ y, c.rate y * tripleExponent β θ α (exposed a' y) (exposed b y) (exposed a y))

theorem prior_highest : c.prior (highest : X → Γ) = 1 :=
  prod_eq_one fun j _ => by simp only [le_highest, Law.pr_true]

/-- The mean of a character under independent values. -/
theorem sum_mass_mul_character (μ : Law Γ) (a : X → Γ) :
    ∑ g : X → Γ, ((∏ j, μ.mass (g j) : ℝ) : ℂ) * character a g = (∏ j, μ.pr (· ≤ a j) : ℝ) := by
  have one (j : X) : μ.pr (· ≤ a j) = ∑ y, μ.mass y * if y ≤ a j then 1 else 0 := by rw [Law.pr_eq, Law.ex_eq_sum_mass]
  simp only [one]
  rw [prod_univ_sum, Fintype.piFinset_univ, Complex.ofReal_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [prod_mul_distrib, Fintype.prod_boole, character, Complex.ofReal_mul]
  split_ifs <;> simp

theorem isGram_prior : IsGram fun a' a : X → Γ => c.prior (a' ⊓ a) := by
  refine (IsGram.sum univ fun (g : X → Γ) _ => (IsGram.rankOne fun a => character a g).smul
    (prod_nonneg (s := univ) fun j _ => c.base.mass_nonneg (g j))).congr fun a' a => ?_
  rw [prior, ← sum_mass_mul_character]
  simp only [conj_character, ← character_mul, Pi.mul_apply]

/-- **A real setting describes an experiment.** The matrix elements are the inner products of the vectors `χ''[θ] χ[α]`. -/
theorem isGram_tripleKernel (θ : ℝ) :
    IsGram fun p q : ℂ × (X → Γ) × (X → Γ) => c.tripleKernel (conj p.1) θ q.1 p.2.2 (p.2.1 ⊓ q.2.1) q.2.2 := by
  refine IsGram.mul ((c.isGram_prior.comp fun p : ℂ × (X → Γ) × (X → Γ) => p.2.1 ⊓ p.2.2).congr fun p q => ?_) ?_
  · simp only [inf_assoc, inf_left_comm p.2.2]
  refine IsGram.of_tendsto (fun n => ?_) fun p q => (Complex.continuous_exp.tendsto _).comp
    (tendsto_finsetSum _ fun y _ => (tendsto_tripleExponent _ _ _ _ _ _).const_mul _)
  obtain ⟨θ', eq⟩ : ∃ θ' : ℝ, near θ n = θ' := by unfold near; split_ifs <;> exact ⟨_, rfl⟩
  refine (IsLogGram.sum (fun y => (isLogGram_tripleExponent (θ := θ') (eq ▸ near_ne_zero θ n)).comp
    fun p : ℂ × (X → Γ) × (X → Γ) => (⟨near p.1 n, near_ne_zero _ _⟩, exposed p.2.1 y, exposed p.2.2 y))
      c.rate_nonneg).exp.congr fun p q => ?_
  simp only [eq, near_conj, exposed_inf, Function.comp_apply]

theorem constr_apply {V : Type} [AddCommMonoid V] [Module ℂ V] (k : (X → Γ) → V) (v : (X → Γ) → ℂ) :
    characters.constr ℂ k v = ∑ a, hat v a • k a := characters.constr_apply_fintype ℂ k v

theorem constr_apply₂ (k : (X → Γ) → (X → Γ) → ℂ) (v g : (X → Γ) → ℂ) :
    characters.constr ℂ (fun a' => characters.constr ℂ fun a => k a' a) v g = ∑ a', ∑ a, hat v a' * hat g a * k a' a := by
  simp only [constr_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem constr_apply₃ (k : (X → Γ) → (X → Γ) → (X → Γ) → ℂ) (v u g : (X → Γ) → ℂ) :
    characters.constr ℂ (fun a' => characters.constr ℂ fun b => characters.constr ℂ fun a => k a' b a) v u g =
      ∑ a', hat v a' * ∑ b, hat u b * ∑ a, hat g a * k a' b a := by
  simp only [constr_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

variable (X) in
/-- The dial for collisions. -/
def dial : Dial (X → Γ) where
  pair β α := characters.constr ℂ fun a' => characters.constr ℂ fun a => c.pairKernel β α a' a
  triple β θ α :=
    characters.constr ℂ fun a' => characters.constr ℂ fun b => characters.constr ℂ fun a => c.tripleKernel β θ α a' b a
  entire v u g := by
    simp only [constr_apply₃, tripleKernel]
    fun_prop
  pair_one β α := by
    simp only [constr_apply₂, mul_assoc, ← mul_sum, sum_hat_one]
    simp [pairKernel, prior_highest, exposed_highest, pairExponent_empty]
  triple_one β θ α v g := by
    have (a : X → Γ) : a ⊓ highest = a := inf_eq_left.2 fun j => le_highest _ j
    simp only [constr_apply₂, constr_apply₃, mul_assoc, ← mul_sum, sum_hat_one]
    simp only [tripleKernel, pairKernel, exposed_highest, tripleExponent_empty, this]
  triple_self β θ v u g := by
    simp only [constr_apply₂, constr_apply₃, mul_assoc, ← mul_sum, sum_hat_product]
    simp only [tripleKernel, pairKernel, exposed_inf, tripleExponent_self, inf_assoc]
  positive θ u := by
    refine ((c.isGram_tripleKernel θ).combination
      (fun (p : ℂ × ((X → Γ) → ℂ)) (k : (X → Γ) × (X → Γ)) => hat u k.1 * hat p.2 k.2) fun p k => (p.1, k)).congr
      fun p q => ?_
    simp only [constr_apply₃, sum_hat_product, hat_star, Fintype.sum_prod_type]
    simp only [mul_sum, map_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_eq (β α : ℂ) (v g : (X → Γ) → ℂ) :
    (c.dial X).pair β α v g = ∑ a', ∑ a, hat v a' * hat g a * c.pairKernel β α a' a := constr_apply₂ _ v g

theorem triple_eq (β θ α : ℂ) (v u g : (X → Γ) → ℂ) :
    (c.dial X).triple β θ α v u g = ∑ a', ∑ b, ∑ a, hat v a' * hat u b * hat g a * c.tripleKernel β θ α a' b a :=
  (constr_apply₃ _ v u g).trans (by simp only [mul_sum, mul_assoc])

/-- At the setting 0 the input is uniform. -/
theorem prior_mul_exp (a : X → Γ) :
    c.prior a * Complex.exp (∑ y, c.rate y * -((exposed a y).card : ℂ)) =
      (∑ g, character a g) / Fintype.card (X → Γ) := by
  have exponent : ∑ y, c.rate y * -((exposed a y).card : ℝ) = ∑ j, -∑ y, if a j < y then c.rate y else 0 := by
    rw [sum_neg_distrib, sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, exposed]; ring
  have real : c.prior a * Real.exp (∑ y, c.rate y * -((exposed a y).card : ℝ)) = ∏ j, (unif Γ).pr (· ≤ a j) := by
    rw [exponent, Real.exp_sum, prior, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => c.uniform (a j)
  have mean := sum_mass_mul_character (unif Γ) a
  rw [← real] at mean
  simp only [mass_unif, prod_const, card_univ, ← mul_sum] at mean
  push_cast at mean
  rw [← mean, Fintype.card_fun]
  push_cast
  ring

end Clusters
end CollisionMemory
