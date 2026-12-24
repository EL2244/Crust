import Shared.LinearAlgebra.Frobenius
import Shared.LinearAlgebra.Projections

/-!
# Density matrices and their spectra

An ensemble of real states is a matrix `V` with one column for each state, scaled by the square root of its probability.
Its density matrix is `V * Vᵀ`. This file has the Frobenius inner product `⟪M, N⟫` and the spectral decomposition of
`V * Vᵀ` on its support.
-/

noncomputable section

namespace ThreeQueryLCC.Guess

open Matrix Finset

variable {H K X : Type} [Fintype H] [Fintype K] [Fintype X]

/-! ## The Frobenius inner product -/

/-- The Frobenius inner product. -/
def frob (M N : Matrix H X ℝ) : ℝ := ∑ x, ∑ h, M h x * N h x

@[inherit_doc] scoped notation "⟪" M ", " N "⟫" => frob M N

/-- The sum of the squares of the entries. -/
scoped notation "‖" M "‖²" => frob M M

section

variable (M M' N N' : Matrix H X ℝ)

theorem frob_comm : ⟪M, N⟫ = ⟪N, M⟫ := by simp only [frob, mul_comm]

theorem frob_eq_trace : ⟪M, N⟫ = (Mᵀ * N).trace := rfl

theorem frob_self : ‖M‖² = M.frobeniusNorm ^ 2 := trace_conjTranspose_mul_self_eq_frobeniusNorm_sq M

@[simp] theorem frob_zero_right : ⟪M, 0⟫ = 0 := by simp [frob]
theorem frob_add_left : ⟪M + M', N⟫ = ⟪M, N⟫ + ⟪M', N⟫ := by simp [frob, add_mul, sum_add_distrib]
theorem frob_add_right : ⟪M, N + N'⟫ = ⟪M, N⟫ + ⟪M, N'⟫ := by simp [frob, mul_add, sum_add_distrib]
theorem frob_sub_left : ⟪M - M', N⟫ = ⟪M, N⟫ - ⟪M', N⟫ := by simp [frob, sub_mul, sum_sub_distrib]
theorem frob_sub_right : ⟪M, N - N'⟫ = ⟪M, N⟫ - ⟪M, N'⟫ := by simp [frob, mul_sub, sum_sub_distrib]
theorem frob_smul_left (c : ℝ) : ⟪c • M, N⟫ = c * ⟪M, N⟫ := by simp [frob, mul_sum, mul_assoc]
theorem frob_smul_right (c : ℝ) : ⟪M, c • N⟫ = c * ⟪M, N⟫ := by rw [frob_comm, frob_smul_left, frob_comm]

theorem frob_sum_right (N : K → Matrix H X ℝ) : ⟪M, ∑ k, N k⟫ = ∑ k, ⟪M, N k⟫ := by
  simp only [frob_eq_trace, Matrix.mul_sum, trace_sum]

theorem frob_mul_left (Y : Matrix H K ℝ) (M : Matrix K X ℝ) : ⟪Y * M, N⟫ = ⟪M, Yᵀ * N⟫ := by
  simp only [frob_eq_trace, transpose_mul, Matrix.mul_assoc]

theorem frob_mul_right (M : Matrix H K ℝ) (Y : Matrix K X ℝ) : ⟪M * Y, N⟫ = ⟪M, N * Yᵀ⟫ := by
  simp only [frob_eq_trace, transpose_mul, Matrix.mul_assoc, trace_mul_comm Yᵀ]

theorem frob_self_nonneg : 0 ≤ ‖M‖² := frob_self M ▸ sq_nonneg _

theorem frob_add_smul_self (t : ℝ) : ‖M + t • N‖² = ‖M‖² + 2 * t * ⟪M, N⟫ + t ^ 2 * ‖N‖² := by
  simp only [frob_add_left, frob_add_right, frob_smul_left, frob_smul_right, frob_comm N M]
  ring

theorem frob_sub_smul_self (t : ℝ) : ‖M - t • N‖² = ‖M‖² - 2 * t * ⟪M, N⟫ + t ^ 2 * ‖N‖² := by
  rw [sub_eq_add_neg, ← neg_smul, frob_add_smul_self]
  ring

theorem two_mul_frob_le (t : ℝ) : 2 * t * ⟪M, N⟫ ≤ t ^ 2 * ‖M‖² + ‖N‖² := by
  linarith [frob_sub_smul_self N M t, frob_self_nonneg (N - t • M), congrArg (2 * t * ·) (frob_comm M N)]

theorem frob_sub_self_le : ‖M - N‖² ≤ 2 * ‖M‖² + 2 * ‖N‖² := by
  simp only [frob_sub_left, frob_sub_right]
  linarith [two_mul_frob_le M N (-1), frob_comm M N]

end

/-! ## The spectrum on the support -/

variable [DecidableEq H]

/-- The density matrix `V * Vᵀ` as a combination of mutually orthogonal projections, with positive coefficients. Some of
the projections may be zero. -/
structure Spectrum (V : Matrix H X ℝ) where
  value : H → ℝ
  proj : H → Matrix H H ℝ
  pos : ∀ a, 0 < value a
  symm : ∀ a, (proj a)ᵀ = proj a
  orthogonal : OrthogonalIdempotents proj
  sum_eq : ∑ a, value a • proj a = V * Vᵀ

theorem nonempty_spectrum (V : Matrix H X ℝ) : Nonempty (Spectrum V) := by
  have psd : (V * Vᵀ).PosSemidef := posSemidef_self_mul_conjTranspose V
  obtain ⟨U, d, h⟩ : ∃ U d, (V * Vᵀ).IsDiagonalization U d := ⟨_, _, psd.1.isDiagonalization⟩
  refine ⟨fun a => if 0 < d a then d a else 1, fun a => if 0 < d a then vecMulVec (Uᵀ a) (Uᵀ a) else 0,
    fun a => ?_, fun a => ?_, OrthogonalIdempotents.iff_mul_eq.2 fun a b => ?_, ?_⟩
  · split_ifs with ha
    exacts [ha, one_pos]
  · split_ifs <;> simp
  · have orth : Uᵀ a ⬝ᵥ Uᵀ b = if a = b then 1 else 0 := h.star_col_dotProduct a b
    split_ifs <;> simp_all [vecMulVec_mul_vecMulVec]
  · refine (sum_congr rfl fun a _ => ?_).trans h.eq_sum.symm
    obtain ha | ha := (h.posSemidef_iff.1 psd a).eq_or_lt
    · simp [← ha]
    · simp [ha]

/-- The spectrum of the density matrix `V * Vᵀ`. -/
def spectrum (V : Matrix H X ℝ) : Spectrum V := (nonempty_spectrum V).some

namespace Spectrum

variable {V : Matrix H X ℝ} (S : Spectrum V)

theorem mul (a b : H) : S.proj a * S.proj b = if a = b then S.proj a else 0 := S.orthogonal.mul_eq a b

theorem proj_mul_density (a : H) : S.proj a * (V * Vᵀ) = S.value a • S.proj a := by
  simp [← S.sum_eq, Matrix.mul_sum, S.mul]

theorem density_mul_proj (a : H) : V * Vᵀ * S.proj a = S.value a • S.proj a := by
  simp [← S.sum_eq, Matrix.sum_mul, S.mul]

/-- Different spectral components of the ensemble are uncorrelated. -/
theorem component_mul_transpose (a b : H) :
    S.proj a * V * (S.proj b * V)ᵀ = if a = b then S.value a • S.proj a else 0 := by
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ V, S.proj_mul_density, S.symm, Matrix.smul_mul, S.mul]
  simp

/-- The states of the ensemble lie in the support of its density matrix. -/
theorem sum_proj_mul : ∑ a, S.proj a * V = V := by
  have h : (∑ a, S.proj a - 1) * (V * Vᴴ) = 0 := by
    simp [Matrix.sub_mul, Matrix.sum_mul, S.proj_mul_density, S.sum_eq]
  rwa [mul_self_mul_conjTranspose_eq_zero, Matrix.sub_mul, Matrix.sum_mul, Matrix.one_mul, sub_eq_zero] at h

/-- Bessel's inequality. -/
theorem sum_dotProduct_le (z : H → ℝ) : ∑ a, z ⬝ᵥ S.proj a *ᵥ z ≤ z ⬝ᵥ z := by
  have total : IsStarProjection (∑ a, S.proj a) :=
    ⟨S.orthogonal.isIdempotentElem_sum, isSelfAdjoint_sum _ fun a _ => S.symm a⟩
  simpa [sub_mulVec, sum_mulVec, dotProduct_sum] using total.one_sub.posSemidef.dotProduct_mulVec_nonneg z

end Spectrum

end ThreeQueryLCC.Guess
