import AdviceCollisions.Mean.Dial
import CollisionMemory.Surroundings.Contraction

/-!
# The product of two states (Definition 6.8)

The matrix element of a segment `U` is the pairing of `U[θ]` with the Poisson product `G'[β] *_θ G[α]` of the states after and
before it. We call that product the surroundings of the segment. The Cauchy–Schwarz inequality separates the segment from its
surroundings, whether `θ` is real or complex.
-/

noncomputable section
namespace AdviceCollisions
open Finset ComplexConjugate Shared.Quantum CollisionMemory CollisionMemory.Surroundings
open scoped ComplexOrder
variable {X Γ Kind L O E : Type} [DecidableEq X] {β θ α : ℂ}

/-- Pairing with a product whose second factor is trivial gives a matrix element:
`(χ''[θ] *_θ' 1[α'], χ'[β] *_θ χ[α]) = (χ'[β], χ''[θ] χ[α])`, whatever `θ'` and `α'` are. -/
theorem productExponent_trivial (θ' α' : ℂ) (hθ : θ ≠ 0) (hβ : β ≠ 0) (hα : α ≠ 0) (A' A U : Finset X) :
    productExponent θ θ' β α θ α' A' A U ∅ = tripleExponent β θ α A' U A := by
  obtain ⟨e, corner⟩ : ∃ e : ℂ → ℂ → ℂ → ℂ, ∀ x y z w, quadratic A' A U ∅ x y z w + higher θ θ' A' A U ∅ x y z w = e x y z :=
    ⟨fun x y z => quadratic A' A U ∅ x y z 0 + higher θ θ' A' A U ∅ x y z 0, by simp [quadratic, higher, own]⟩
  rw [← productExponent_empty θ' hθ hβ hα]
  simp only [productExponent, corner, combine, scalarPart, vectorPart, firstDifferences, mixedDifference]
  ring

namespace Mixture
variable [Fintype X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype Kind] [Fintype L] [Fintype O] [Fintype E]
  (p : Mixture Γ Kind) (c : Clusters Γ)

/-- The inner product of two Poisson products at the setting `θ`. Each is given by two nonzero settings and two characters. -/
def productKernel (θ : ℂ) (u v : (ℂ × ℂ) × Two X Γ) : ℂ :=
  c.prior (meet (u.2, v.2)) * Complex.exp (∑ z, p.rate c z * productExponent (p.scale z * θ) (conj (p.scale z * θ))
    (p.scale z * v.1.1) (p.scale z * v.1.2) (conj (p.scale z * u.1.1)) (conj (p.scale z * u.1.2))
    (exposed v.2.1 z.1) (exposed v.2.2 z.1) (exposed u.2.1 z.1) (exposed u.2.2 z.1))

/-- The norm of the Poisson product of `conj G'` at the setting `β` and `G` at the setting `α`, contracted over `E`. Its square is
a sum over four characters. -/
def productNorm (G' : (X → Γ) → Ket (O × E)) (G : (X → Γ) → Ket (L × E)) (β θ α : ℂ) : ℝ :=
  √(∑ a, coefficient G' G G' G a * p.productKernel c θ ((β, α), a.1) ((β, α), a.2)).re

theorem isGram_productKernel (θ : ℂ) : IsGram (p.productKernel (X := X) c θ) := by
  choose γ K gram eq using fun z => productExponent_eq (X := X) (p.scale z * θ)
  let part (z : Γ × Kind) (u : (ℂ × ℂ) × Two X Γ) : (ℂ × ℂ) × Finset X × Finset X :=
    ((p.scale z * u.1.1, p.scale z * u.1.2), exposed u.2.1 z.1, exposed u.2.2 z.1)
  refine (((c.isGram_prior (X := X)).comp fun u : (ℂ × ℂ) × Two X Γ => u.2.1 ⊓ u.2.2).mul
    ((IsGram.rankOne fun u => Complex.exp (∑ z, p.rate c z * γ z (part z u))).mul
      (IsGram.sum univ fun z _ => ((gram z).comp (part z)).smul (p.rate_nonneg c z)).exp)).congr fun u v => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, map_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg (_ * Complex.exp ·) (sum_congr rfl fun z _ => ?_)
  rw [map_mul, Complex.conj_ofReal, ← mul_add, ← mul_add, ← eq]

/-- The Cauchy–Schwarz inequality, for one function `u` and one combination `x` of products of characters. We write `u[θ]` as its
product with the trivial character. -/
theorem norm_sum_tripleKernel_le (hβ : β ≠ 0) (hθ : θ ≠ 0) (hα : α ≠ 0) (u : (X → Γ) → ℂ) (x : Two X Γ → ℂ) :
    ‖∑ b, ∑ a, hat u b * x a * p.tripleKernel c β θ α a.1 b a.2‖ ≤ √((p.dial X c).pair (conj θ) θ (star u) u).re *
      √(∑ a', ∑ a, conj (x a') * x a * p.productKernel c θ ((β, α), a') ((β, α), a)).re := by
  have inf_highest (a : X → Γ) : a ⊓ highest = a := inf_eq_left.2 fun j => le_highest (a j) j
  have scaled {x : ℂ} (hx : x ≠ 0) (z : Γ × Kind) : p.scale z * x ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (p.scale_pos z).ne') hx
  have cross {β α : ℂ} (hβ : β ≠ 0) (hα : α ≠ 0) (b : X → Γ) (a : Two X Γ) :
      p.productKernel c θ ((conj θ, 1), b, highest) ((β, α), a) = p.tripleKernel c β θ α a.1 b a.2 := by
    simp only [productKernel, tripleKernel, meet, inf_highest, exposed_highest, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      productExponent_trivial _ _ (scaled hθ _) (scaled hβ _) (scaled hα _)]
    rw [← inf_assoc, inf_comm b]
  have alone (b b' : X → Γ) : p.tripleKernel c (conj θ) θ 1 b' b highest = p.pairKernel c (conj θ) θ b' b := by
    simp [tripleKernel, pairKernel, inf_highest, exposed_highest, tripleExponent, pairExponent, meanExponent, link, mixedSlope]
  have key := ((p.isGram_productKernel (X := X) c θ).combination (κ := (X → Γ) ⊕ Two X Γ)
    (fun side : Bool => if side then Sum.elim (fun b => conj (hat u b)) 0 else Sum.elim 0 x)
    fun _ => Sum.elim (fun b => ((conj θ, 1), b, highest)) fun a => ((β, α), a)).cauchy_schwarz true false
  simp only [Fintype.sum_sum_type, ite_true, Bool.false_eq_true, ite_false, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    map_zero, mul_zero, zero_mul, sum_const_zero, add_zero, zero_add, Complex.conj_conj, cross hβ hα,
    cross (show conj θ ≠ 0 by simpa using hθ) one_ne_zero, alone] at key
  refine key.trans_eq (congrArg (fun z : ℂ => √z.re * _) ?_)
  rw [p.pair_eq, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hat_star, mul_comm (hat u _)]

/-- **A matrix element is at most the size of the segment times the norm of its surroundings.** The size of the segment is summed
over the basis states `l` of the memory from which it starts. -/
theorem norm_matrixElement_le (hβ : β ≠ 0) (hθ : θ ≠ 0) (hα : α ≠ 0) (G' : (X → Γ) → Ket (O × E))
    (U : (X → Γ) → Matrix O L ℂ) (G : (X → Γ) → Ket (L × E)) :
    ‖(p.dial X c).matrixElement G' U G β θ α‖ ≤
      √(∑ l, (p.dial X c).size (fun g o => U g o l) θ ^ 2) * p.productNorm c G' G β θ α := by
  have expand : (p.dial X c).matrixElement G' U G β θ α = ∑ i : O × L, ∑ b, ∑ a : Two X Γ,
      hat (fun g => U g i.1 i.2) b * productHat G' G a i * p.tripleKernel c β θ α a.1 b a.2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun o _ => sum_congr rfl fun l _ => ?_
    simp only [p.triple_eq, hat_star, productHat, contract, hatKet, Fintype.sum_prod_type, mul_sum, sum_mul]
    refine (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun b _ => sum_comm.trans
      (sum_congr rfl fun a' _ => sum_comm.trans (sum_congr rfl fun a _ => sum_congr rfl fun e _ => ?_))))
    ring
  have segment (u : (X → Γ) → ℂ) : 0 ≤ ((p.dial X c).pair (conj θ) θ (star u) u).re :=
    (Complex.le_def.1 ((p.dial X c).isGram_pair.nonneg (θ, u))).1
  rw [expand]
  refine (norm_sum_le_of_le _ fun i _ => p.norm_sum_tripleKernel_le c hβ hθ hα _ fun a => productHat G' G a i).trans
    ((Real.sum_sqrt_mul_sqrt_le _ (fun i => segment _) fun i => (Complex.le_def.1
      ((p.isGram_productKernel c θ).combination_nonneg (fun a => ((β, α), a)) fun a => productHat G' G a i)).1).trans_eq ?_)
  refine congrArg₂ (√· * √·) ?_ ?_
  · rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Dial.size, Dial.overlap, Complex.re_sum, Real.sq_sqrt (sum_nonneg fun _ _ => segment _)]
  · rw [← Complex.re_sum, Fintype.sum_prod_type (α₁ := Two X Γ), sum_comm]
    refine congrArg _ (sum_congr rfl fun a' _ => sum_comm.trans (sum_congr rfl fun a _ => ?_))
    rw [← sum_mul]
    rfl

end Mixture
end AdviceCollisions
