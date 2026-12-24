import PlantedClique.Gaussians.Polar
import PlantedClique.Gaussians.Spheres

/-!
# Uniform orthonormal frames

A Gaussian matrix is invariant under rotations, and if it is at least as tall as it is wide, then it has independent
columns with probability 1. So its polar factor is an orthonormal frame whose law is invariant too. There is only one
such law, and this is how we recognize the bases that the parties announce as uniform.
-/

noncomputable section

namespace PlantedClique

open Finset Function Matrix MeasureTheory
open scoped Kronecker

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-! ## Symmetries of a Gaussian matrix -/

theorem gaussianMatrix_map_transpose : (gaussianMatrix I J).map (·ᵀ) = gaussianMatrix J I := by
  have swap : ((gaussian (I × J)).map fun g (c : J × I) => g c.swap) = gaussian (J × I) :=
    Random.ext ((gaussian (I × J)).toMeasure_map.trans (stdGaussian_map_comp Prod.swap_injective))
  rw [gaussianMatrix, gaussianMatrix, ← swap, Random.map_map, Random.map_map]
  rfl

variable [DecidableEq I] [DecidableEq J]

/-- A Gaussian matrix is invariant under rotations on the left, since these act as rotations on the list of its
entries. -/
theorem gaussianMatrix_map_rotation {R : Matrix I I ℝ} (hR : Rᵀ * R = 1) :
    (gaussianMatrix I J).map (R * ·) = gaussianMatrix I J := by
  have flat := gaussian_map_orthonormal_rows (F := R ⊗ₖ (1 : Matrix J J ℝ)) <| by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, mul_eq_one_comm.1 hR, transpose_one, one_mul, one_kronecker_one]
  conv_rhs => rw [gaussianMatrix, ← flat]
  rw [gaussianMatrix, Random.map_map, Random.map_map]
  exact congrArg _ (funext fun g => Matrix.ext fun i j => by
    simp [Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply])

/-- The same on the right. -/
theorem gaussianMatrix_map_mul_rotation {R : Matrix J J ℝ} (hR : Rᵀ * R = 1) :
    (gaussianMatrix I J).map (· * R) = gaussianMatrix I J := by
  conv_rhs => rw [← gaussianMatrix_map_transpose, ← gaussianMatrix_map_rotation (R := Rᵀ) (mul_eq_one_comm.1 hR)]
  rw [← gaussianMatrix_map_transpose (I := J), Random.map_map, Random.map_map]
  simp only [transpose_mul, transpose_transpose]

omit [DecidableEq J] in
/-- A Gaussian matrix sends a unit vector to a Gaussian vector. -/
theorem gaussianMatrix_map_mulVec {u : J → ℝ} (hu : l2Norm u = 1) : (gaussianMatrix I J).map (· *ᵥ u) = gaussian I := by
  let F : Matrix I (I × J) ℝ := of fun i c => if c.1 = i then u c.2 else 0
  have acts (g : I × J → ℝ) : F *ᵥ g = (of fun i j => g (i, j)) *ᵥ u := funext fun i => by
    simp [F, mulVec, dotProduct, Fintype.sum_prod_type_right, mul_comm]
  have orthonormal : F * Fᵀ = 1 := Matrix.ext fun i k => (congrFun (acts (F k)) i).trans <| by
    by_cases same : i = k <;> simp [F, mulVec, Matrix.one_apply, same, dotProduct_self_of_unit hu]
  rw [← gaussian_map_orthonormal_rows orthonormal, gaussianMatrix, Random.map_map]
  simp only [acts]

/-! ## Independent columns -/

/-- A polynomial that is not zero everywhere is almost nowhere zero. -/
theorem ae_gaussian_ne_zero {p : MvPolynomial K ℝ} {x₀ : K → ℝ} (somewhere : p.eval x₀ ≠ 0) :
    ∀ᵐ x ∂stdGaussian K, p.eval x ≠ 0 := by
  classical
  -- Start from `x₀`, and make one coordinate after another Gaussian.
  suffices ∀ S : Finset K, ∀ᵐ x ∂stdGaussian K, p.eval (S.piecewise x x₀) ≠ 0 by
    simpa only [piecewise_univ] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ae_of_all _ fun _ => by rwa [piecewise_empty]
  | insert i S _ ih =>
    have event : MeasurableSet {x | p.eval ((insert i S).piecewise x x₀) ≠ 0} :=
      measurableSet_support (p.continuous_eval.measurable.fun_comp (by unfold Finset.piecewise; fun_prop))
    rw [stdGaussian, ← Measure.pi_map_update _ i, ae_map_iff measurable_update'.aemeasurable event]
    refine (Measure.ae_prod_iff_ae_ae (measurable_update' event)).2 (ih.mono fun x nonzero => ?_)
    -- In the coordinate `i` we have a nonzero polynomial, and a Gaussian avoids its finitely many roots.
    let q : Polynomial ℝ := p.aeval (update (fun j => .C (S.piecewise x x₀ j)) i .X)
    have value (s : ℝ) : q.eval s = p.eval (update (S.piecewise x x₀) i s) := by
      rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
      simp [apply_update fun _ => Polynomial.eval s]
    have nontrivial : q ≠ 0 := fun zero => nonzero (by simpa [zero] using (value (S.piecewise x x₀ i)).symm)
    filter_upwards [(Polynomial.finite_setOfPred_isRoot nontrivial).countable.ae_notMem stdNormal] with s avoids
    rwa [show (insert i S).piecewise (update x i s) x₀ = update (S.piecewise x x₀) i s by ext; grind [Finset.piecewise],
      ← value]

omit [DecidableEq I] in
/-- If some choice of `G` makes the columns of `A + P G Q` independent, then a Gaussian choice does. -/
theorem ae_polar_orthonormal (A : Matrix I J ℝ) (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (G₀ : Matrix I J ℝ)
    (independent : ((A + P * G₀ * Q)ᵀ * (A + P * G₀ * Q)).det ≠ 0) :
    ∀ᵐ G ∂(gaussianMatrix I J).toMeasure, (polar (A + P * G * Q))ᵀ * polar (A + P * G * Q) = 1 := by
  -- The determinant of the Gram matrix is a polynomial in the entries of `G`.
  let C : ℝ → MvPolynomial (I × J) ℝ := MvPolynomial.C
  let Z := A.map C + P.map C * mvPolynomialX I J ℝ * Q.map C
  have value (G : Matrix I J ℝ) :
      (Zᵀ * Z).det.eval (fun c => G c.1 c.2) = ((A + P * G * Q)ᵀ * (A + P * G * Q)).det := by
    have entries : Z.map (MvPolynomial.eval fun c => G c.1 c.2) = A + P * G * Q := by ext; simp [Z, C, Matrix.mul_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, entries]
  refine Random.ae_map_of ((ae_gaussian_ne_zero ((value G₀).trans_ne independent)).mono fun g nonzero => ?_)
  exact polar_orthonormal (value _ ▸ nonzero)

/-- Gaussian noise makes the columns of any tall matrix independent. -/
theorem ae_polar_add_orthonormal (tall : Fintype.card J ≤ Fintype.card I) (A : Matrix I J ℝ) :
    ∀ᵐ G ∂(gaussianMatrix I J).toMeasure, (polar (A + G))ᵀ * polar (A + G) = 1 := by
  obtain ⟨U, hU⟩ := exists_frame tall
  simpa using ae_polar_orthonormal A 1 1 (U - A) (by simp [hU])

/-- The same for the rows of a wide matrix. -/
theorem ae_polar_add_orthonormal_rows (wide : Fintype.card J ≤ Fintype.card I) (A : Matrix J I ℝ) :
    ∀ᵐ G ∂(gaussianMatrix J I).toMeasure, polar (A + G) * (polar (A + G))ᵀ = 1 := by
  rw [← gaussianMatrix_map_transpose, Random.ae_map]
  filter_upwards [ae_polar_add_orthonormal wide Aᵀ] with G columns
  rwa [show A + Gᵀ = (Aᵀ + G)ᵀ from rfl, polar_transpose]

/-! ## The uniform frame -/

variable (I J) in
/-- A uniform matrix with orthonormal columns, if `I` is at least as large as `J`. If it is square, this is Haar's
measure on the orthogonal group. -/
def frame : Random (Matrix I J ℝ) := (gaussianMatrix I J).map polar

/-- With probability 1 the columns are indeed orthonormal. -/
theorem ae_frame (tall : Fintype.card J ≤ Fintype.card I) : ∀ᵐ U ∂(frame I J).toMeasure, Uᵀ * U = 1 := by
  rw [frame, Random.ae_map]
  simpa only [zero_add] using ae_polar_add_orthonormal tall 0

theorem frame_map_rotation {R : Matrix I I ℝ} (hR : Rᵀ * R = 1) : (frame I J).map (R * ·) = frame I J := by
  conv_rhs => rw [frame, ← gaussianMatrix_map_rotation hR]
  rw [frame, Random.map_map, Random.map_map]
  simp only [polar_isometry_mul hR]

theorem frame_map_mul_rotation {R : Matrix J J ℝ} (hR : Rᵀ * R = 1) : (frame I J).map (· * R) = frame I J := by
  conv_rhs => rw [frame, ← gaussianMatrix_map_mul_rotation hR]
  rw [frame, Random.map_map, Random.map_map]
  simp only [polar_mul_rotation hR]

/-- An invariant frame has the law of any fixed frame after a uniform rotation. -/
theorem eq_rotated_of_invariant {ν : Random (Matrix I J ℝ)} (orthonormal : ∀ᵐ U ∂ν.toMeasure, Uᵀ * U = 1)
    (invariant : ∀ R : Matrix I I ℝ, Rᵀ * R = 1 → ν.map (R * ·) = ν) {U₀ : Matrix I J ℝ} (h₀ : U₀ᵀ * U₀ = 1) :
    ν = (frame I I).map (· * U₀) :=
  calc ν = (frame I I).bind fun R => ν.map (R * ·) :=
        ((Random.bind_congr_ae ((ae_frame le_rfl).mono invariant)).trans (Random.bind_const _ ν)).symm
    _ = ν.bind fun U => (frame I I).map (· * U) := (frame I I).bind_comm ν (f := fun R U => .pure (R * U))
    _ = ν.bind fun _ => (frame I I).map (· * U₀) := by
        refine Random.bind_congr_ae (orthonormal.mono fun U hU => ?_)
        obtain ⟨R, hR, rfl⟩ := exists_isometry_mul_eq_of_gram_eq (A := U) (B := U₀) le_rfl (hU.trans h₀.symm)
        conv_rhs => rw [← frame_map_mul_rotation (R := R) hR]
        rw [Random.map_map]
        simp only [Matrix.mul_assoc]
    _ = _ := Random.bind_const _ _

/-- The uniform frame is the only one that is invariant under rotations. This is not the uniqueness of Haar's measure,
since tall frames do not form a group. -/
theorem eq_frame_of_invariant (tall : Fintype.card J ≤ Fintype.card I) {ν : Random (Matrix I J ℝ)}
    (orthonormal : ∀ᵐ U ∂ν.toMeasure, Uᵀ * U = 1) (invariant : ∀ R : Matrix I I ℝ, Rᵀ * R = 1 → ν.map (R * ·) = ν) :
    ν = frame I J := by
  obtain ⟨U, hU⟩ := exists_frame tall
  exact (eq_rotated_of_invariant orthonormal invariant hU).trans
    (eq_rotated_of_invariant (ae_frame tall) (fun _ => frame_map_rotation) hU).symm

/-- A uniform frame sends every unit vector to a uniform one. -/
theorem frame_map_mulVec (tall : Fintype.card J ≤ Fintype.card I) {o : J → ℝ} (ho : l2Norm o = 1) :
    (frame I J).map (· *ᵥ o) = sphere I := by
  have spherical : Spherical ((frame I J).map (· *ᵥ o)) := .of_invariant fun R hR => by
    conv_rhs => rw [← frame_map_rotation hR]
    rw [Random.map_map, Random.map_map]
    simp only [mulVec_mulVec]
  rw [← spherical.bind_shell, Random.map_bind, ← Random.bind_const (frame I J) (sphere I)]
  exact Random.bind_congr_ae ((ae_frame tall).mono fun U hU => by rw [l2Norm_isometry_mulVec hU, ho, shell_one])

end PlantedClique
