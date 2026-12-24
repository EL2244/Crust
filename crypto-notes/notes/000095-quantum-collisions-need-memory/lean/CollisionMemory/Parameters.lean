import CollisionMemory.Statements

/-! # The parameters of Theorem 3.3 -/

noncomputable section
namespace CollisionMemory

/-- The bound on the slope (equation 6.6). -/
def Υ (T S h ℓ : ℕ) : ℝ := √(W T S h ℓ) / 100

theorem W_nonneg (T S h ℓ : ℕ) : 0 ≤ W T S h ℓ := by unfold W; positivity

theorem Υ_nonneg (T S h ℓ : ℕ) : 0 ≤ Υ T S h ℓ := div_nonneg (Real.sqrt_nonneg _) (by norm_num)

theorem Υ_sq (T S h ℓ : ℕ) : Υ T S h ℓ ^ 2 = W T S h ℓ / 10000 := by
  rw [Υ, div_pow, Real.sq_sqrt (W_nonneg T S h ℓ)]; norm_num

end CollisionMemory
