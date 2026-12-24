import GroupDiameter.Definitions
import GroupDiameter.Background.Matrices
import Shared.Algebra.Representations.Basic
import Shared.Probability.Basic

/-! # Fourier transforms of measures (Section 4)

A representation `φ` turns a measure `μ` into a matrix `φ(μ)`, and convolution into matrix multiplication. The proof is
about positive definite measures, for which all these matrices are positive semidefinite. Hölder's inequality reduces
any convolution to that case. -/

noncomputable section

open Finset Matrix
open scoped ComplexOrder

namespace GroupDiameter

variable {G m : Type} [Group G] [Fintype m] [DecidableEq m] (φ : UnitaryRep G m)

theorem ex_mul (μ₁ μ₂ : Law G) (f : G → ℝ) : (μ₁ * μ₂).ex f = μ₁.ex fun g₁ => μ₂.ex fun g₂ => f (g₁ * g₂) := rfl

/-- The paper's `μ̃`: the distribution of `g⁻¹ g'`, for independent samples `g` and `g'` from `μ`. -/
def symmetrize (μ : Law G) : Law G := μ.map (·⁻¹) * μ

variable [Fintype G]

omit [Group G] [Fintype m] [DecidableEq m] in
private theorem sum_mass_bind (μ : Law G) (f : G → Law G) (A : G → Matrix m m ℂ) :
    ∑ x, ((μ.bind f).mass x : ℂ) • A x = ∑ g, (μ.mass g : ℂ) • ∑ x, ((f g).mass x : ℂ) • A x := by
  simp only [Law.mass_bind, μ.ex_eq_sum_mass, Complex.ofReal_sum, Complex.ofReal_mul, sum_smul, smul_sum, mul_smul]
  exact sum_comm

omit [Group G] [Fintype m] [DecidableEq m] in
private theorem sum_mass_map (μ : Law G) (f : G → G) (A : G → Matrix m m ℂ) :
    ∑ x, ((μ.map f).mass x : ℂ) • A x = ∑ g, (μ.mass g : ℂ) • A (f g) := by
  classical
  rw [Law.map, sum_mass_bind]
  simp only [Law.mass_pure, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_smul, one_smul,
    zero_smul, sum_ite_eq, mem_univ, ite_true]

/-- The Fourier transform `φ(μ) = ∑ μ(g) φ(g)`. -/
def transform : Law G →* Matrix m m ℂ where
  toFun μ := φ.fourier fun g => μ.mass g
  map_one' := by
    rw [UnitaryRep.fourier, show (1 : Law G) = (1 : Law G).map fun _ => 1 from rfl, sum_mass_map, ← sum_smul,
      ← Complex.ofReal_sum]
    simp
  map_mul' μ₁ μ₂ := by
    refine (sum_mass_bind μ₁ _ _).trans ?_
    simp only [UnitaryRep.fourier, sum_mass_map, map_mul, sum_mul, smul_mul_assoc]
    simp only [mul_sum, mul_smul_comm]

theorem transform_apply (μ : Law G) : transform φ μ = ∑ g, (μ.mass g : ℂ) • φ g := rfl

theorem transform_symmetrize (μ : Law G) : transform φ (symmetrize μ) = (transform φ μ)ᴴ * transform φ μ := by
  rw [symmetrize, map_mul]
  congr 1
  rw [transform_apply, sum_mass_map, transform_apply, conjTranspose_sum]
  simp [φ.apply_inv]

theorem opNorm_transform_le (μ : Law G) : (transform φ μ).opNorm ≤ 1 := by
  refine (opNorm_sum_le _ _).trans ((sum_le_sum fun g _ => ?_).trans μ.sum_mass.le)
  rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (μ.mass_nonneg g)]
  exact mul_le_of_le_one_right (μ.mass_nonneg g) (opNorm_le_one_of_unitary (φ.mem_unitaryGroup g))

theorem re_trace_transform_mul (ν : Law G) (B : Matrix m m ℂ) :
    (transform φ ν * B).trace.re = ν.ex fun g => (φ g * B).trace.re := by
  simp [transform_apply, sum_mul, trace_sum, ν.ex_eq_sum_mass]

/-- The trace of `φ(ν)`. We take its real part, which for the symmetric group changes nothing. -/
def tr (ν : Law G) : ℝ := (transform φ ν).trace.re

theorem tr_eq_ex (ν : Law G) : tr φ ν = ν.ex fun g => (φ.character g).re := by
  simpa only [mul_one, tr, UnitaryRep.character] using re_trace_transform_mul φ ν 1

/-- Hölder's inequality for a convolution of `r` measures, where `p r = 2 k`: some factor `μ` has
`‖φ(μ₁ * ⋯ * μ_r)‖_p ^ p ≤ tr φ(μ̃ ^ k)`. -/
theorem holder {μs : List (Law G)} (p : ℕ) {k : ℕ} (hk : k ≠ 0) (h : p * μs.length = 2 * k) :
    ∃ μ ∈ μs, (transform φ μs.prod).schattenNorm p ^ p ≤ tr φ (symmetrize μ ^ k) := by
  simpa only [tr, map_pow, transform_symmetrize, map_list_prod] using exists_schattenNorm_prod_le (transform φ) hk h

/-! ## Positive definite measures -/

/-- A measure is positive definite if its transform at every representation is positive semidefinite. -/
def PositiveDefinite (ν : Law G) : Prop :=
  ∀ ⦃m : Type⦄ [Fintype m] [DecidableEq m] (φ : UnitaryRep G m), (transform φ ν).PosSemidef

theorem positiveDefinite_symmetrize (μ : Law G) : PositiveDefinite (symmetrize μ) := fun _ _ _ φ => by
  rw [transform_symmetrize]
  exact posSemidef_conjTranspose_mul_self _

namespace PositiveDefinite

variable {ν : Law G} (hν : PositiveDefinite ν)
include hν

theorem pow (k : ℕ) : PositiveDefinite (ν ^ k) := fun _ _ _ φ => by
  rw [map_pow]
  exact (hν φ).pow k

theorem tr_nonneg : 0 ≤ tr φ ν := (hν φ).re_trace_nonneg

theorem tr_pow_le {k : ℕ} (hk : 1 ≤ k) : tr φ (ν ^ k) ≤ tr φ ν ^ k := by
  rw [tr, map_pow]
  exact re_trace_pow_le (hν φ) hk

end PositiveDefinite

end GroupDiameter
