import CliqueToHypergraph.Tensor.Smoothing
import Shared.LinearAlgebra.Orthonormal

/-!
# A uniform rotation makes every unit vector uniform

A rotation is any orthogonal matrix. These form a compact group, and the uniform law on it is the Haar measure.
-/

noncomputable section

namespace CliqueToHypergraph.Pca

open Matrix MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The orthogonal matrices. -/
abbrev Rotation (ι : Type) [Fintype ι] [DecidableEq ι] := orthogonalGroup ι ℝ

theorem mul_transpose_rotation (O : Rotation ι) : O.1 * O.1ᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).1 O.2

theorem rotate_dotProduct_rotate (O : Rotation ι) (x y : ι → ℝ) : (O.1 *ᵥ x) ⬝ᵥ (O.1 *ᵥ y) = x ⬝ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, (mem_orthogonalGroup_iff' ι ℝ).1 O.2, one_mulVec]

theorem exists_rotation [Nonempty ι] {x y : ι → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ∃ O : Rotation ι, O.1 *ᵥ x = y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have axis {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) : ∃ O : Rotation ι, O.1 *ᵥ Pi.single i 1 = v := by
    obtain ⟨U, hU, rfl⟩ := exists_unitary_col_eq (v := v) hv i
    exact ⟨⟨U, hU⟩, mulVec_single_one U i⟩
  obtain ⟨U, rfl⟩ := axis hx
  obtain ⟨V, rfl⟩ := axis hy
  exact ⟨V * U⁻¹, by rw [mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel_right]⟩

instance : BorelSpace (Rotation ι) :=
  have : BorelSpace (Matrix ι ι ℝ) := Pi.borelSpace (X := fun _ : ι => ι → ℝ)
  Subtype.borelSpace _

instance : CompactSpace (Rotation ι) :=
  isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : ℝ) 1).matrix.of_isClosed_subset isClosed_unitary
    fun _ h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j)

/-- The uniform law on rotations, as the Haar measure that is invariant on the right and has mass 1. -/
abbrev uniformRotation (ι : Type) [Fintype ι] [DecidableEq ι] : Measure (Rotation ι) := (Measure.haarMeasure ⊤).inv

instance : IsProbabilityMeasure (uniformRotation ι) :=
  ⟨by rw [Measure.inv_apply, Set.inv_univ]; exact Measure.haarMeasure_self⟩

/-- **A uniform rotation of a fixed unit vector is uniform on the sphere.** Its law is the same for all unit vectors, so
we may as well start from a uniform one, and no rotation changes the law of that. -/
theorem integral_rotate [Nonempty ι] {f : (ι → ℝ) → ℝ} (hf : IsTest f) {x : ι → ℝ} (unit : x ⬝ᵥ x = 1) :
    ∫ O, f (O.1 *ᵥ x) ∂uniformRotation ι = ∫ y, f y ∂uniformSphere ι := by
  have anyVector : ∀ᵐ y ∂uniformSphere ι,
      ∫ O, f (O.1 *ᵥ y) ∂uniformRotation ι = ∫ O, f (O.1 *ᵥ x) ∂uniformRotation ι := by
    filter_upwards [uniformSphere_ae_unit] with y hy
    obtain ⟨U, rfl⟩ := exists_rotation unit (y := y) (by simpa only [sq, dotProduct] using hy)
    simpa only [Submonoid.coe_mul, mulVec_mulVec]
      using integral_mul_right_eq_self (μ := uniformRotation ι) (fun O => f (O.1 *ᵥ x)) U
  have anyRotation (O : Rotation ι) : ∫ y, f (O.1 *ᵥ y) ∂uniformSphere ι = ∫ y, f y ∂uniformSphere ι := by
    rw [← integral_map (φ := fun y => O.1 *ᵥ y) (by fun_prop) hf.measurable.aestronglyMeasurable,
      uniformSphere_map_mulVec (mul_transpose_rotation O)]
  have fubini := integral_integral_swap (μ := uniformSphere ι) (ν := uniformRotation ι) (f := fun y O => f (O.1 *ᵥ y))
    (hf.comp (measurable_snd.subtype_val.mulVec measurable_fst)).integrable
  simpa only [integral_congr_ae anyVector, anyRotation, integral_const, probReal_univ, one_smul] using fubini

/-- So for a random unit vector of any law, some fixed rotation makes `f` as large as it is on a uniform one. -/
theorem exists_rotation_integral_le [Nonempty ι] {f : (ι → ℝ) → ℝ} (hf : IsTest f) {Ω : Type} (μ : Law Ω)
    {x : Ω → ι → ℝ} (unit : ∀ ω ∈ μ.support, x ω ⬝ᵥ x ω = 1) :
    ∃ O : Rotation ι, ∫ y, f y ∂uniformSphere ι ≤ μ.ex fun ω => f (O.1 *ᵥ x ω) := by
  have test (ω : Ω) : IsTest fun O : Rotation ι => f (O.1 *ᵥ x ω) :=
    hf.comp (measurable_subtype_coe.mulVec measurable_const)
  simpa only [μ.ex_congr_support fun ω h => integral_rotate hf (unit ω h), μ.ex_const]
    using exists_ex_integral_le μ (uniformRotation ι) test

end CliqueToHypergraph.Pca
