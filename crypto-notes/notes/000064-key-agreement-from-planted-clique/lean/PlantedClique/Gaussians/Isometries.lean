import PlantedClique.Gaussians.Measurability
import Shared.LinearAlgebra.Projections
import Shared.LinearAlgebra.SingularValues

/-!
# Unit vectors and orthonormal columns

A real matrix `U` has orthonormal columns if `Uᵀ * U = 1`. We call it a *frame*, and if it is square a *rotation*,
whatever its determinant. The arguments by symmetry need enough of these: a reflection that takes one vector to another,
and a completion of a frame to a basis.
-/

noncomputable section

namespace PlantedClique

open Matrix

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J] {x : I → ℝ}

theorem adjoint_dotProduct (A : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) : (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ A *ᵥ y := by
  rw [dotProduct_mulVec, mulVec_transpose]

omit [Fintype I] in
theorem rankOne_mulVec (u : I → ℝ) (v w : J → ℝ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

/-! ## Unit vectors -/

/-- The unit vector in the direction of `x`, or 0 if `x = 0`. -/
def unit (x : I → ℝ) : I → ℝ := (l2Norm x)⁻¹ • x

@[fun_prop] theorem measurable_unit {x : Ω → I → ℝ} (hx : Measurable x) : Measurable fun ω => unit (x ω) := by
  unfold unit; fun_prop

theorem l2Norm_smul_of_nonneg {c : ℝ} (nonneg : 0 ≤ c) (x : I → ℝ) : l2Norm (c • x) = c * l2Norm x := by
  rw [l2Norm_real_smul, abs_of_nonneg nonneg]

theorem l2Norm_unit (nonzero : x ≠ 0) : l2Norm (unit x) = 1 := l2Norm_normalize nonzero

theorem l2Norm_unit_le (x : I → ℝ) : l2Norm (unit x) ≤ 1 := by
  rw [unit, l2Norm_smul_of_nonneg (by positivity)]
  exact inv_mul_le_one_of_le₀ le_rfl (by positivity)

theorem l2Norm_smul_unit (x : I → ℝ) : l2Norm x • unit x = x := by
  obtain rfl | nonzero := eq_or_ne x 0
  · simp
  · exact smul_inv_smul₀ (l2Norm_pos.2 nonzero).ne' x

theorem unit_smul_of_unit {c : ℝ} (pos : 0 < c) (hx : l2Norm x = 1) : unit (c • x) = x := by
  rw [unit, l2Norm_smul_of_nonneg pos.le, hx, mul_one, inv_smul_smul₀ pos.ne']

theorem dotProduct_self_of_unit (hx : l2Norm x = 1) : x ⬝ᵥ x = 1 := by
  rw [dotProduct_self_eq_l2Norm_sq, hx, one_pow]

theorem ne_zero_of_unit (hx : l2Norm x = 1) : x ≠ 0 := l2Norm_pos.1 (hx ▸ one_pos)

theorem nonempty_of_unit (hx : l2Norm x = 1) : Nonempty I := (Function.ne_iff.1 (ne_zero_of_unit hx)).nonempty

/-! ## Orthonormal columns -/

variable [DecidableEq J] {U : Matrix I J ℝ}

theorem unit_orthonormal_mulVec (hU : Uᵀ * U = 1) (x : J → ℝ) : unit (U *ᵥ x) = U *ᵥ unit x := by
  rw [unit, l2Norm_isometry_mulVec hU, unit, mulVec_smul]

theorem transpose_orthonormal_mulVec (hU : Uᵀ * U = 1) (x : J → ℝ) : Uᵀ *ᵥ U *ᵥ x = x := by
  rw [mulVec_mulVec, hU, one_mulVec]

open WithLp EuclideanSpace in
/-- The mirror between two vectors of the same length takes one to the other. It fixes the vectors that have the same
inner product with both. -/
theorem exists_reflection [DecidableEq I] {a b : I → ℝ} (same : l2Norm a = l2Norm b) :
    ∃ R : Matrix I I ℝ, Rᵀ * R = 1 ∧ Rᵀ *ᵥ a = b ∧ ∀ v, a ⬝ᵥ v = b ⬝ᵥ v → R *ᵥ v = v := by
  let mirror := (ℝ ∙ (toLp 2 b - toLp 2 a))ᗮ.reflection
  let R : Matrix I I ℝ := toEuclideanLin.symm mirror.toLinearMap
  have orthogonal : Rᵀ * R = 1 := (mirror.toMatrix_mem_unitaryGroup (basisFun I ℝ) (basisFun I ℝ)).1
  have acts (v : I → ℝ) : R *ᵥ v = mirror (toLp 2 v) :=
    congr(ofLp ($(toEuclideanLin.apply_symm_apply mirror.toLinearMap) (toLp 2 v)))
  simp only [l2Norm_eq_norm_toLp] at same
  have swaps : R *ᵥ b = a := by rw [acts, Submodule.reflection_sub same.symm]
  refine ⟨R, orthogonal, by rw [← swaps, transpose_orthonormal_mulVec orthogonal], fun v fixed => ?_⟩
  rw [acts, Submodule.reflection_mem_subspace_eq_self]
  simp [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, EuclideanSpace.inner_toLp_toLp, fixed]

/-- Some orthonormal frame takes a given vector to any other of the same length. -/
theorem exists_orthonormal_mulVec (tall : Fintype.card J ≤ Fintype.card I) {o : J → ℝ} {v : I → ℝ}
    (same : l2Norm v = l2Norm o) : ∃ U : Matrix I J ℝ, Uᵀ * U = 1 ∧ U *ᵥ o = v := by
  have gram : v ⬝ᵥ v = o ⬝ᵥ o := by simp only [dotProduct_self_eq_l2Norm_sq, same]
  obtain ⟨U, hU, maps⟩ := exists_isometry_mul_eq_of_gram_eq (A := replicateCol Unit v) (B := replicateCol Unit o) tall
    (Matrix.ext fun _ _ => gram)
  exact ⟨U, hU, funext fun i => congrFun (congrFun maps i) ()⟩

theorem exists_frame (tall : Fintype.card J ≤ Fintype.card I) : ∃ U : Matrix I J ℝ, Uᵀ * U = 1 :=
  (exists_orthonormal_mulVec tall (o := 0) (v := 0) (by simp)).imp fun _ => And.left

/-- Orthonormal columns can be completed to an orthonormal basis. -/
theorem exists_orthonormal_completion [DecidableEq I] (hU : Uᵀ * U = 1) : ∃ (k : ℕ) (V : Matrix I (Fin k) ℝ),
    k + Fintype.card J = Fintype.card I ∧ Vᵀ * V = 1 ∧ Uᵀ * V = 0 ∧ V * Vᵀ = 1 - U * Uᵀ := by
  have projection : IsStarProjection (U * Uᵀ) :=
    .of_isHermitian (isHermitian_mul_conjTranspose_self U) <| by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  obtain ⟨V, hV : Vᵀ * V = 1, spans : V * Vᵀ = _⟩ := projection.one_sub.exists_isometry
  have count : (1 - U * Uᵀ).trace = ((1 - U * Uᵀ).rank : ℝ) := projection.one_sub.trace_eq_rank
  rw [trace_sub, trace_mul_comm, hU, trace_one, trace_one] at count
  refine ⟨_, V, by exact_mod_cast (sub_eq_iff_eq_add.1 count).symm, hV, ?_, spans⟩
  calc Uᵀ * V = Uᵀ * (V * Vᵀ) * V := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]
    _ = 0 := by rw [spans]; simp [Matrix.mul_sub, ← Matrix.mul_assoc, hU]

end PlantedClique
