import PlantedClique.Gaussians.Measurability
import Shared.LinearAlgebra.SingularValues
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# The polar factor of a matrix

The polar factor Z (ZᵀZ)^(-1/2) replaces every nonzero singular value of Z by 1. If the columns of Z are independent, it
is an orthonormal basis of their span. Unlike the basis that Gram and Schmidt construct, it commutes with rotations on
both sides. It is Lipschitz on matrices whose columns are nearly orthonormal already.
-/

noncomputable section

namespace PlantedClique

open Filter Matrix Topology

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J] {Z Z' : Matrix I J ℝ} {ε : ℝ}

/-- The matrix (ZᵀZ)^(-1/2), which is taken to be 0 on the kernel of `Z`. -/
def whitening (Z : Matrix I J ℝ) : Matrix J J ℝ := cfc (fun x => (√x)⁻¹) (Zᵀ * Z)

/-- The polar factor Z (ZᵀZ)^(-1/2). -/
def polar (Z : Matrix I J ℝ) : Matrix I J ℝ := Z * whitening Z

omit [Fintype J] [DecidableEq J] in
theorem isHermitian_gram (Z : Matrix I J ℝ) : (Zᵀ * Z).IsHermitian := isHermitian_conjTranspose_mul_self Z

theorem whitening_transpose (Z : Matrix I J ℝ) : (whitening Z)ᵀ = whitening Z := by
  rw [← conjTranspose_eq_transpose_of_trivial, whitening, (isHermitian_cfc _ _).eq]

/-! ## Algebra -/

/-- The polar factor keeps the singular vectors and drops the singular values. -/
theorem polar_eq_of_isSVD [DecidableEq K] {U : Matrix I K ℝ} {σ : K → ℝ} {V : Matrix J K ℝ} (h : Z.IsSVD U σ V)
    (nonzero : ∀ i, σ i ≠ 0) : polar Z = U * Vᵀ := by
  have inverse : whitening Z = V * diagonal (fun i => (σ i)⁻¹) * Vᵀ := h.cfc_eq (f := (·⁻¹)) _root_.inv_zero
  have factors : Z = U * diagonal σ * Vᵀ := h.eq
  have orthonormal : Vᵀ * V = 1 := h.right
  rw [polar, inverse, factors]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ, orthonormal, Matrix.one_mul, ← Matrix.mul_assoc (diagonal σ), diagonal_mul_diagonal]
  simp [nonzero]

/-- The polar factor lengthens no vector, even if the columns are dependent. -/
theorem opNorm_polar_le (Z : Matrix I J ℝ) : (polar Z).opNorm ≤ 1 := by
  obtain ⟨U, V, h⟩ := Z.exists_isSVD
  exact polar_eq_of_isSVD h Subtype.property ▸ h.opNorm_mul_le_one

theorem polar_transpose [DecidableEq I] (Z : Matrix I J ℝ) : polar Zᵀ = (polar Z)ᵀ := by
  obtain ⟨U, V, h⟩ := Z.exists_isSVD
  rw [polar_eq_of_isSVD h Subtype.property, transpose_mul, transpose_transpose]
  exact polar_eq_of_isSVD h.conjTranspose Subtype.property

/-- Rotating a matrix rotates its polar factor. -/
theorem polar_isometry_mul [DecidableEq I] {R : Matrix K I ℝ} (hR : Rᵀ * R = 1) (Z : Matrix I J ℝ) :
    polar (R * Z) = R * polar Z := by
  rw [polar, whitening, transpose_mul, Matrix.mul_assoc Zᵀ, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul, Matrix.mul_assoc]
  rfl

theorem polar_mul_rotation [DecidableEq I] {R : Matrix J J ℝ} (hR : Rᵀ * R = 1) (Z : Matrix I J ℝ) :
    polar (Z * R) = polar Z * R := by
  rw [← transpose_inj, ← polar_transpose, transpose_mul, polar_isometry_mul (R := Rᵀ) (mul_eq_one_comm.1 hR),
    polar_transpose, transpose_mul]

/-- The polar factor does not depend on the scale. -/
theorem polar_smul {c : ℝ} (pos : 0 < c) (Z : Matrix I J ℝ) : polar (c • Z) = polar Z := by
  simp only [polar, whitening, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [(isHermitian_gram Z).smul_cfc, ← Matrix.mul_smul, ← (isHermitian_gram Z).cfc_const_mul]
  simp only [Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self pos.le, mul_inv, mul_inv_cancel_left₀ pos.ne']

/-- The polar factor maps a right singular vector to its left singular vector. -/
theorem polar_mulVec {v : I → ℝ} {o : J → ℝ} {σ : ℝ} (pos : 0 < σ) (forth : Z *ᵥ o = σ • v) (back : Zᵀ *ᵥ v = σ • o) :
    polar Z *ᵥ o = v := by
  have eigen : (Zᵀ * Z) *ᵥ o = (σ * σ) • o := by rw [← mulVec_mulVec, forth, mulVec_smul, back, smul_smul]
  rw [polar, ← mulVec_mulVec, whitening, (isHermitian_gram Z).cfc_mulVec eigen, mulVec_smul, forth,
    Real.sqrt_mul_self pos.le, inv_smul_smul₀ pos.ne']

/-- The polar factor of independent columns is orthonormal. -/
theorem polar_orthonormal (independent : (Zᵀ * Z).det ≠ 0) : (polar Z)ᵀ * polar Z = 1 := by
  have pos : (Zᵀ * Z).PosDef := (posSemidef_conjTranspose_mul_self Z).posDef_iff_det_ne_zero.2 independent
  rw [polar, transpose_mul, whitening_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Zᵀ, whitening, pos.1.self_mul_cfc,
    ← pos.1.cfc_mul, ← pos.1.cfc_one]
  refine pos.cfc_congr fun x hx => ?_
  rw [mul_left_comm, ← mul_inv, Real.mul_self_sqrt hx.le, mul_inv_cancel₀ hx.ne']

/-! ## Measurability -/

open scoped Matrix.Norms.L2Operator in
/-- A continuous function of the eigenvalues of ZᵀZ is continuous in `Z`. -/
private theorem continuous_cfc_gram {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun Z : Matrix I J ℝ => cfc f (Zᵀ * Z) :=
  Continuous.cfc_of_mem_nhdsSet (A := Matrix J J ℝ) (p := IsSelfAdjoint) f univ_mem
    (continuous_id.matrix_transpose.matrix_mul continuous_id) isHermitian_gram hf.continuousOn

/-- The function 1 / √x jumps at 0, but it is a pointwise limit of continuous functions. -/
@[fun_prop] theorem measurable_whitening : Measurable (whitening : Matrix I J ℝ → _) := by
  let f (k : ℕ) (x : ℝ) := √x / (√x * √x + 1 / (k + 1))
  have continuous (k : ℕ) : Continuous (f k) := .div (by fun_prop) (by fun_prop) fun x => by positivity
  have limit (x : ℝ) : Tendsto (f · x) atTop (𝓝 (√x)⁻¹) := by
    obtain zero | nonzero := eq_or_ne √x 0
    · simp [f, zero]
    · simpa only [add_zero, div_self_mul_self'] using! (tendsto_const_nhds (x := √x)).div
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (√x * √x)) (by simpa only [add_zero, mul_self_ne_zero])
  refine measurable_of_entries fun i j => measurable_of_tendsto_metrizable
    (fun k => ((continuous_cfc_gram (continuous k)).matrix_elem i j).measurable) (tendsto_pi_nhds.2 fun Z => ?_)
  simp only [whitening, fun f => ((isHermitian_gram Z).isDiagonalization.cfc f).eq, Matrix.mul_apply (N := _ᴴ),
    mul_diagonal]
  exact tendsto_finsetSum _ fun l _ => ((limit _).const_mul _).mul_const _

@[fun_prop] theorem measurable_polar : Measurable (polar : Matrix I J ℝ → _) := by unfold polar; fun_prop

/-! ## Nearly orthonormal columns -/

/-- The squares of all singular values of `Z` are within `ε` of 1. -/
def NearlyOrthonormal (ε : ℝ) (Z : Matrix I J ℝ) : Prop := (Zᵀ * Z - 1).opNorm ≤ ε

@[fun_prop] theorem measurable_nearlyOrthonormal (ε : ℝ) : Measurable (NearlyOrthonormal ε : Matrix I J ℝ → _) := by
  unfold NearlyOrthonormal; fun_prop

omit [DecidableEq J] in
theorem opNorm_gram_sub_le (Z Z' : Matrix I J ℝ) :
    (Zᵀ * Z - Z'ᵀ * Z').opNorm ≤ (Z.opNorm + Z'.opNorm) * (Z - Z').opNorm := by
  have split : Zᵀ * Z - Z'ᵀ * Z' = Zᵀ * (Z - Z') + (Z - Z')ᵀ * Z' := by
    simp only [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  have first := opNorm_mul_le Zᵀ (Z - Z')
  have second := opNorm_mul_le (Z - Z')ᵀ Z'
  rw [opNorm_transpose] at first second
  rw [split]
  linarith [opNorm_add_le (Zᵀ * (Z - Z')) ((Z - Z')ᵀ * Z')]

/-- Two matrices near the identity are no farther apart than their squares. -/
theorem opNorm_sub_le_of_squares {R R' : Matrix J J ℝ} (h : (R - 1).opNorm ≤ 1 / 2) (h' : (R' - 1).opNorm ≤ 1 / 2) :
    (R - R').opNorm ≤ (R * R - R' * R').opNorm := by
  have twice : (2 : ℝ) • (R - R') = R * R - R' * R' - ((R - 1) * (R - R') + (R - R') * (R' - 1)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, two_smul]
    abel
  have error : ((R - 1) * (R - R') + (R - R') * (R' - 1)).opNorm
      ≤ 1 / 2 * (R - R').opNorm + (R - R').opNorm * (1 / 2) :=
    (opNorm_add_le _ _).trans (add_le_add (opNorm_mul_le_of_le h le_rfl) (opNorm_mul_le_of_le le_rfl h'))
  have total := opNorm_sub_le (R * R - R' * R') ((R - 1) * (R - R') + (R - R') * (R' - 1))
  rw [← twice, opNorm_real_smul, abs_two] at total
  linarith

private theorem abs_inv_sqrt_sub_one_le {x : ℝ} (low : 1 / 2 ≤ x) : |(√x)⁻¹ - 1| ≤ |x - 1| := by
  have root : 1 / 2 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have square := Real.mul_self_sqrt (by linarith : 0 ≤ x)
  have inverse := inv_mul_cancel₀ (by linarith : √x ≠ 0)
  have product : ((√x)⁻¹ - 1) * (√x + x) = 1 - x := by linear_combination (1 + √x) * inverse - (√x)⁻¹ * square
  calc |(√x)⁻¹ - 1| ≤ |(√x)⁻¹ - 1| * |√x + x| :=
        le_mul_of_one_le_right (abs_nonneg _) (le_trans (by linarith) (le_abs_self _))
    _ = |x - 1| := by rw [← abs_mul, product, abs_sub_comm]

namespace NearlyOrthonormal

theorem mono {ε' : ℝ} (h : NearlyOrthonormal ε Z) (le : ε ≤ ε') : NearlyOrthonormal ε' Z := le_trans h le

theorem opNorm_le (h : NearlyOrthonormal ε Z) : Z.opNorm ≤ 1 + ε / 2 := by
  have square : (Zᵀ * Z).opNorm = Z.opNorm ^ 2 := opNorm_conjTranspose_mul_self Z
  linarith [(opNorm_sub_opNorm_le _ _).trans h, opNorm_one_le (n := J) (𝕜 := ℝ), sq_nonneg (Z.opNorm - 1)]

/-- A small change keeps the columns nearly orthonormal. -/
theorem perturb {δ : ℝ} (h : NearlyOrthonormal ε Z) (near : (Z' - Z).opNorm ≤ δ) (small : ε + δ ≤ 1) :
    NearlyOrthonormal (ε + 3 * δ) Z' := by
  have sum : Z'.opNorm + Z.opNorm ≤ 3 := by linarith [h.opNorm_le, opNorm_sub_opNorm_le Z' Z]
  have change := (opNorm_gram_sub_le Z' Z).trans (mul_le_mul sum near (opNorm_nonneg _) (by norm_num))
  exact ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add change h)).trans_eq (add_comm _ _)

/-- There is little to whiten. It is enough to check this on each eigenvalue of ZᵀZ. -/
theorem whitening_sub_one (h : NearlyOrthonormal ε Z) (small : ε ≤ 1 / 2) : (whitening Z - 1).opNorm ≤ ε := by
  have spectral := (isHermitian_gram Z).isDiagonalization
  have one := isDiagonalization_one spectral.1
  refine (((spectral.cfc _).sub one).opNorm_le_iff ((opNorm_nonneg _).trans h)).2 fun j => ?_
  have near : |(isHermitian_gram Z).eigenvalues j - 1| ≤ ε := ((spectral.sub one).abs_le_opNorm j).trans h
  exact (abs_inv_sqrt_sub_one_le (by linarith [(abs_le.1 near).1])).trans near

theorem opNorm_whitening_le (h : NearlyOrthonormal (1 / 2) Z) : (whitening Z).opNorm ≤ 3 / 2 := by
  linarith [(opNorm_sub_opNorm_le _ _).trans (h.whitening_sub_one le_rfl), opNorm_one_le (n := J) (𝕜 := ℝ)]

theorem det_ne_zero (h : NearlyOrthonormal (1 / 2) Z) : (Zᵀ * Z).det ≠ 0 := by
  have spectral := (isHermitian_gram Z).isDiagonalization
  refine ((spectral.posDef_iff.2 fun j => ?_).det_pos).ne'
  linarith [(abs_le.1 (((spectral.sub (isDiagonalization_one spectral.1)).abs_le_opNorm j).trans h)).1]

theorem whitening_sq_mul (h : NearlyOrthonormal (1 / 2) Z) : whitening Z * whitening Z * (Zᵀ * Z) = 1 := by
  rw [Matrix.mul_assoc, mul_eq_one_comm, ← polar_orthonormal h.det_ne_zero]
  simp only [polar, transpose_mul, whitening_transpose, Matrix.mul_assoc]

/-- The whitening is Lipschitz, because its square is the inverse of ZᵀZ. -/
theorem whitening_sub_le (h : NearlyOrthonormal (1 / 2) Z) (h' : NearlyOrthonormal (1 / 2) Z') :
    (whitening Z - whitening Z').opNorm ≤ 16 * (Z - Z').opNorm := by
  have gram : (Z'ᵀ * Z' - Zᵀ * Z).opNorm ≤ 3 * (Z - Z').opNorm := by
    rw [opNorm_sub_comm]
    exact (opNorm_gram_sub_le Z Z').trans (by gcongr; linarith [h.opNorm_le, h'.opNorm_le])
  have square {Z : Matrix I J ℝ} (h : NearlyOrthonormal (1 / 2) Z) : (whitening Z * whitening Z).opNorm ≤ 9 / 4 :=
    (opNorm_mul_le_of_le h.opNorm_whitening_le h.opNorm_whitening_le).trans (by norm_num)
  calc _ ≤ (whitening Z * whitening Z - whitening Z' * whitening Z').opNorm :=
        opNorm_sub_le_of_squares (h.whitening_sub_one le_rfl) (h'.whitening_sub_one le_rfl)
    _ = (whitening Z * whitening Z * (Z'ᵀ * Z' - Zᵀ * Z) * (whitening Z' * whitening Z')).opNorm := by
        rw [Matrix.mul_sub, Matrix.sub_mul, h.whitening_sq_mul, Matrix.mul_assoc _ (Z'ᵀ * Z'),
          mul_eq_one_comm.1 h'.whitening_sq_mul, Matrix.mul_one, Matrix.one_mul]
    _ ≤ 9 / 4 * (3 * (Z - Z').opNorm) * (9 / 4) := opNorm_mul_le_of_le (opNorm_mul_le_of_le (square h) gram) (square h')
    _ ≤ _ := by linarith [opNorm_nonneg (Z - Z')]

/-- The polar factor is Lipschitz on matrices with nearly orthonormal columns. -/
theorem polar_sub_le (h : NearlyOrthonormal (1 / 2) Z) (h' : NearlyOrthonormal (1 / 2) Z') :
    (polar Z - polar Z').opNorm ≤ 22 * (Z - Z').opNorm :=
  calc _ = (Z * (whitening Z - whitening Z') + (Z - Z') * whitening Z').opNorm := by
        simp only [polar, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
    _ ≤ (Z * (whitening Z - whitening Z')).opNorm + ((Z - Z') * whitening Z').opNorm := opNorm_add_le _ _
    _ ≤ (1 + 1 / 2 / 2) * (16 * (Z - Z').opNorm) + (Z - Z').opNorm * (3 / 2) :=
        add_le_add (opNorm_mul_le_of_le h.opNorm_le (h.whitening_sub_le h'))
          (opNorm_mul_le_of_le le_rfl h'.opNorm_whitening_le)
    _ ≤ _ := by linarith [opNorm_nonneg (Z - Z')]

end NearlyOrthonormal

end PlantedClique
