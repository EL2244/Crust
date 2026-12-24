import CollisionMemory.Surroundings.Contraction

/-!
# Separating a segment from its surroundings (equation 2.2)

The matrix element of a segment is the pairing of the segment `u[θ]` with the Poisson product `G'[β] *_θ G[α]` of the states
on either side. We apply the Cauchy–Schwarz inequality to this pairing, which is valid whether `θ` is real or complex.
-/

noncomputable section
namespace CollisionMemory.Surroundings
open Finset Shared.Quantum ComplexConjugate
open scoped ComplexOrder
variable {X Γ L O E : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype L] [Fintype O]
  [Fintype E] (c : Clusters Γ)

/-- The inner product of two Poisson products at the setting `θ`. Each is given by two settings and two characters. -/
def productKernel (θ : ℂ) (p q : (ℂ × ℂ) × Two X Γ) : ℂ :=
  c.prior (meet (p.2, q.2)) * Complex.exp (∑ y, c.rate y * productExponent θ (conj θ) q.1.1 q.1.2 (conj p.1.1) (conj p.1.2)
    (exposed q.2.1 y) (exposed q.2.2 y) (exposed p.2.1 y) (exposed p.2.2 y))

theorem isGram_productKernel (θ : ℂ) : IsGram (productKernel (X := X) c θ) := by
  obtain ⟨γ, K, gram, eq⟩ := productExponent_eq (X := X) θ
  let sets (y : Γ) (p : (ℂ × ℂ) × Two X Γ) := (p.1, exposed p.2.1 y, exposed p.2.2 y)
  refine (((c.isGram_prior (X := X)).comp fun p : (ℂ × ℂ) × Two X Γ => p.2.1 ⊓ p.2.2).mul
    ((IsGram.rankOne fun p => Complex.exp (∑ y, c.rate y * γ (sets y p))).mul
      (IsGram.sum univ fun y _ => (gram.comp (sets y)).smul (c.rate_nonneg y)).exp)).congr fun p q => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, map_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg (_ * Complex.exp ·) (sum_congr rfl fun y _ => ?_)
  rw [map_mul, Complex.conj_ofReal, ← mul_add, ← mul_add, ← eq]

variable {β θ α : ℂ}

/-- The Cauchy–Schwarz inequality, for one function `u` and one combination `x` of products of characters. -/
theorem norm_sum_tripleKernel_le (hβ : β ≠ 0) (hθ : θ ≠ 0) (hα : α ≠ 0) (u : (X → Γ) → ℂ) (x : Two X Γ → ℂ) :
    ‖∑ b, ∑ a, hat u b * x a * c.tripleKernel β θ α a.1 b a.2‖ ≤ √((c.dial X).pair (conj θ) θ (star u) u).re *
      √(∑ a', ∑ a, conj (x a') * x a * productKernel c θ ((β, α), a') ((β, α), a)).re := by
  have inf_top (a : X → Γ) : a ⊓ highest = a := inf_eq_left.2 fun j => le_highest (a j) j
  have cross {β α : ℂ} (hβ : β ≠ 0) (hα : α ≠ 0) (b : X → Γ) (a : Two X Γ) :
      productKernel c θ ((conj θ, 1), b, highest) ((β, α), a) = c.tripleKernel β θ α a.1 b a.2 := by
    simp only [productKernel, Clusters.tripleKernel, meet, inf_top, exposed_highest, Complex.conj_conj, map_one,
      productExponent_empty _ hθ hβ hα]
    rw [← inf_assoc, inf_comm b]
  have own (b b' : X → Γ) : c.tripleKernel (conj θ) θ 1 b' b highest = c.pairKernel (conj θ) θ b' b := by
    simp [Clusters.tripleKernel, Clusters.pairKernel, inf_top, exposed_highest, tripleExponent, pairExponent, meanExponent,
      link, mixedSlope]
  have key := ((isGram_productKernel (X := X) c θ).combination (κ := (X → Γ) ⊕ Two X Γ)
    (fun side : Bool => if side then Sum.elim (fun b => conj (hat u b)) 0 else Sum.elim 0 x)
    fun _ => Sum.elim (fun b => ((conj θ, 1), b, highest)) fun a => ((β, α), a)).cauchy_schwarz true false
  simp only [Fintype.sum_sum_type, ite_true, Bool.false_eq_true, ite_false, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    map_zero, mul_zero, zero_mul, sum_const_zero, add_zero, zero_add, Complex.conj_conj, cross hβ hα,
    cross (show conj θ ≠ 0 by simpa using hθ) one_ne_zero, own] at key
  refine key.trans_eq (congrArg (fun z : ℂ => √z.re * _) ?_)
  rw [c.pair_eq, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hat_star, mul_comm (hat u _)]

/-- **A matrix element is at most the size of the segment times the norm of its surroundings.** -/
theorem norm_matrixElement_le (hβ : β ≠ 0) (hθ : θ ≠ 0) (hα : α ≠ 0) (G' : (X → Γ) → Ket (O × E))
    (U : (X → Γ) → Matrix O L ℂ) (G : (X → Γ) → Ket (L × E)) :
    ‖(c.dial X).matrixElement G' U G β θ α‖ ≤ √(∑ l, (c.dial X).size (fun g o => U g o l) θ ^ 2) *
      √‖∑ a, coefficient G' G G' G a * productKernel c θ ((β, α), a.1) ((β, α), a.2)‖ := by
  have expand : (c.dial X).matrixElement G' U G β θ α = ∑ p : O × L, ∑ b, ∑ a : Two X Γ,
      hat (fun g => U g p.1 p.2) b * productHat G' G a p * c.tripleKernel β θ α a.1 b a.2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun o _ => sum_congr rfl fun l _ => ?_
    simp only [c.triple_eq, hat_star, productHat, contract, hatKet, Fintype.sum_prod_type, mul_sum, sum_mul]
    refine (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun b _ => sum_comm.trans
      (sum_congr rfl fun a' _ => sum_comm.trans (sum_congr rfl fun a _ => sum_congr rfl fun e _ => ?_))))
    ring
  have segment (u : (X → Γ) → ℂ) : 0 ≤ ((c.dial X).pair (conj θ) θ (star u) u).re := by
    have := ((c.dial X).positive 0 1).nonneg (θ, u)
    simp only [star_one, mul_one, Dial.triple_one] at this
    exact (Complex.le_def.1 this).1
  rw [expand]
  refine (norm_sum_le_of_le _ fun p _ => norm_sum_tripleKernel_le c hβ hθ hα _ fun a => productHat G' G a p).trans
    ((Real.sum_sqrt_mul_sqrt_le _ (fun p => segment _) fun p => (Complex.le_def.1
      ((isGram_productKernel c θ).combination_nonneg (fun a => ((β, α), a)) fun a => productHat G' G a p)).1).trans ?_)
  refine mul_le_mul (le_of_eq (congrArg _ ?_)) (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (Complex.re_le_norm _)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Dial.size, Dial.overlap, Complex.re_sum, Real.sq_sqrt (sum_nonneg fun _ _ => segment _)]
  · rw [← Complex.re_sum, Fintype.sum_prod_type (α₁ := Two X Γ), sum_comm]
    refine congrArg _ (sum_congr rfl fun a' _ => sum_comm.trans (sum_congr rfl fun a _ => ?_))
    rw [← sum_mul]
    rfl

end CollisionMemory.Surroundings
