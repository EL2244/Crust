import RankBarrier.Background.Generic

/-!
# Flanders's lemma (Lemma 3.1)

Along a curve `M₀ + τ M₁ + τ² M₂`, a vector in the limit of the kernel satisfies one equation for each power of `τ`. The
equation of first order is Flanders's lemma. That of second order will give the splitting lemma.
-/

namespace RankBarrier

open Matrix Polynomial Module

variable {F m n : Type} [Field F] [Infinite F] [Fintype m] [Fintype n]

/-- Somewhere on the curve, the rank is at least the codimension of a space of vectors that stay in the kernel to second
order. -/
private theorem exists_second_order_kernel (M₀ M₁ M₂ : Matrix m n F) :
    ∃ (S : Submodule F (n → F)) (τ : F), Fintype.card n ≤ (M₀ + τ • M₁ + τ ^ 2 • M₂).rank + finrank F S ∧
      ∀ u₀ ∈ S, M₀ *ᵥ u₀ = 0 ∧ ∃ u₁ u₂, M₀ *ᵥ u₁ + M₁ *ᵥ u₀ = 0 ∧ M₀ *ᵥ u₂ + M₁ *ᵥ u₁ + M₂ *ᵥ u₀ = 0 := by
  let M : Matrix m n F[X] := .of fun i j => C (M₀ i j) + C (M₁ i j) * X + C (M₂ i j) * X ^ 2
  obtain ⟨τ, hτ⟩ := (eventually_card_le_rank_add_limitKernel M).exists
  have value : M.map (eval τ) = M₀ + τ • M₁ + τ ^ 2 • M₂ := by ext i j; simp [M]; ring
  refine ⟨limitKernel M, τ, value ▸ hτ, ?_⟩
  rintro u₀ ⟨u, hu, e⟩
  have h (k : ℕ) (i : m) := congrArg (coeff · k) (congrFun hu i)
  refine ⟨?_, fun j => (u j).coeff 1, fun j => (u j).coeff 2, ?_, ?_⟩ <;> ext i
  · simpa [M, mulVec, dotProduct, finsetSum_coeff, e] using h 0 i
  · simpa [M, mulVec, dotProduct, finsetSum_coeff, add_mul, mul_assoc, coeff_X_pow_mul', Finset.sum_add_distrib, e]
      using h 1 i
  · simpa [M, mulVec, dotProduct, finsetSum_coeff, add_mul, mul_assoc, coeff_X_pow_mul', Finset.sum_add_distrib, e]
      using h 2 i

variable {m' n' : Type} [Fintype n'] {M₀ : Matrix m n F} {L : Matrix m' m F} {R : Matrix n n' F}

/-- **Lemma 3.1(a).** The rank that `M₁` has from the kernel of `M₀` to its cokernel can be added to the rank of `M₀`. -/
theorem exists_rank_add_rank_le (hL : L * M₀ = 0) (hR : M₀ * R = 0) (M₁ : Matrix m n F) :
    ∃ τ : F, M₀.rank + (L * M₁ * R).rank ≤ (M₀ + τ • M₁).rank := by
  obtain ⟨S, τ, hτ, hS⟩ := exists_second_order_kernel M₀ M₁ 0
  rw [smul_zero, add_zero] at hτ
  have small : S ≤ LinearMap.ker M₀.mulVecLin ⊓ LinearMap.ker (L * M₁).mulVecLin := fun u₀ hu => by
    obtain ⟨h₀, u₁, -, h₁, -⟩ := hS u₀ hu
    refine ⟨h₀, (?_ : (L * M₁) *ᵥ u₀ = 0)⟩
    simpa [mulVec_add, hL] using congrArg (L *ᵥ ·) h₁
  have large : LinearMap.range (L * M₁ * R).mulVecLin ≤ (LinearMap.ker M₀.mulVecLin).map (L * M₁).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨R *ᵥ v, by simp [hR], mulVec_mulVec _ _ _⟩
  have := Submodule.finrank_mono small
  have : (L * M₁ * R).rank ≤ _ := Submodule.finrank_mono large
  have := Submodule.finrank_map_add_finrank_inf_ker (L * M₁).mulVecLin (LinearMap.ker M₀.mulVecLin)
  have := rank_add_finrank_ker M₀
  exact ⟨τ, by omega⟩

/-- **Lemma 3.1(b).** If the rank cannot be raised in the direction `M₁`, then `M₁` maps the kernel of `M₀` into its image. -/
theorem flanders (hL : L * M₀ = 0) (hR : M₀ * R = 0) {M₁ : Matrix m n F}
    (max : ∀ τ : F, (M₀ + τ • M₁).rank ≤ M₀.rank) : L * M₁ * R = 0 := by
  obtain ⟨τ, hτ⟩ := exists_rank_add_rank_le hL hR M₁
  have := max τ
  exact rank_eq_zero_iff.1 (by omega)

/-- **Flanders's lemma to second order.** Let `G` be a generalized inverse of `M₀`. If the rank does not rise along the
curve, then `M₂` agrees with `M₁ G M₁` from the kernel of `M₀` to its cokernel. -/
theorem flanders_second_order (hL : L * M₀ = 0) (hR : M₀ * R = 0) {G : Matrix n m F} (hG : M₀ * G * M₀ = M₀)
    {M₁ M₂ : Matrix m n F} (max : ∀ τ : F, (M₀ + τ • M₁ + τ ^ 2 • M₂).rank ≤ M₀.rank) :
    L * M₂ * R = L * (M₁ * G * M₁) * R := by
  classical
  obtain ⟨S, τ, hτ, hS⟩ := exists_second_order_kernel M₀ M₁ M₂
  -- The whole kernel of `M₀` persists to second order.
  obtain rfl : S = LinearMap.ker M₀.mulVecLin := Submodule.eq_of_le_of_finrank_le (fun u hu => (hS u hu).1) <| by
    have := rank_add_finrank_ker M₀
    have := max τ
    omega
  have first (u : n → F) (hu : M₀ *ᵥ u = 0) : (L * M₁) *ᵥ u = 0 := by
    obtain ⟨-, u₁, -, h₁, -⟩ := hS u hu
    simpa [mulVec_add, hL] using congrArg (L *ᵥ ·) h₁
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨-, u₁, u₂, h₁, h₂⟩ := hS (R *ᵥ v) (by simp [hR])
  have e₁ := first (u₁ + G *ᵥ M₁ *ᵥ R *ᵥ v) <| by
    rw [eq_neg_of_add_eq_zero_right h₁]
    simp [mulVec_add, mulVec_neg, ← Matrix.mul_assoc, hG]
  have e₂ := congrArg (L *ᵥ ·) h₂
  simp only [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, hL, zero_mulVec, mulVec_zero, zero_add, toLin'_apply] at e₁ e₂ ⊢
  exact add_left_cancel (e₂.trans e₁.symm)

end RankBarrier
