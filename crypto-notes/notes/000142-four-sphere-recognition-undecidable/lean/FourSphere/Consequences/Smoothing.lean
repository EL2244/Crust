import FourSphere.Definitions.Smooth
import FourSphere.Triangulation.Sphere

/-!
# The round sphere is a smoothing of the boundary of the simplex

Place the 5-simplex in `ℝ⁵` with its centre at the origin, and project its boundary radially onto the unit sphere. Every ray
from the origin meets the boundary once, and no ray is tangent to a face. So the projection is a smooth triangulation.
-/
noncomputable section

namespace FourSphere

open Set Function SimplicialComplex
open scoped Manifold ContDiff

namespace IsSmoothing

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

theorem of_plHomeomorphic {X Y : Set (ℕ → ℝ)} (same : PLHomeomorphic X Y) : IsSmoothing n N Y → IsSmoothing n N X
  | ⟨K, f, hK, hf⟩ => ⟨K, f, same.trans hK, hf⟩

theorem nonempty_homeomorph {K : SimplicialComplex} : IsSmoothing n N K.space → Nonempty (K.space ≃ₜ N)
  | ⟨L, _, same, hf, _⟩ => (same.nonempty_homeomorph K.isFiniteDimensional L.isFiniteDimensional).map (·.trans hf.homeomorph)

end IsSmoothing

variable {k : ℕ}

/-- A derivative within a simplex is unique, also on its boundary. -/
theorem uniqueDiffOn_cornerSimplex : UniqueDiffOn ℝ (cornerSimplex k) := by
  have sum : IsLinearMap ℝ fun t : R k => ∑ i, t i :=
    ⟨fun _ _ => Finset.sum_add_distrib, fun _ _ => (Finset.mul_sum ..).symm⟩
  refine uniqueDiffOn_convex ((convex_Ici 0).inter (convex_halfSpace_le sum 1))
    (nonempty_openSimplex.mono (interior_maximal (fun t ht => ?_) isOpen_openSimplex))
  have pos (j) : 0 < weights t j := mem_iInter.1 ht j
  exact ⟨fun i => (pos i.succ).le, (sub_pos.1 (pos 0)).le⟩

/-! ## Radial projection -/

local notation "ℝ⁵" => EuclideanSpace ℝ (Fin (4 + 1))

private instance : Fact (Module.finrank ℝ ℝ⁵ = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩

open Classical in
/-- The direction of a vector that is not zero. -/
private def radial (y : ℝ⁵) : RoundSphere :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩ else ⟨‖y‖⁻¹ • y, by simp [norm_smul, h]⟩

private theorem coe_radial {y : ℝ⁵} (h : y ≠ 0) : (radial y : ℝ⁵) = ‖y‖⁻¹ • y := by rw [radial, dite_eq_right h]

private theorem contMDiffAt_radial {y : ℝ⁵} (h : y ≠ 0) : ContMDiffAt 𝓘(ℝ, ℝ⁵) (𝓡 4) ∞ radial y := by
  let U : TopologicalSpace.Opens ℝ⁵ := ⟨{y | y ≠ 0}, isOpen_ne⟩
  have smooth : ContMDiff 𝓘(ℝ, ℝ⁵) 𝓘(ℝ, ℝ⁵) ∞ fun y : U => ‖y.1‖⁻¹ • y.1 := fun y =>
    (contMDiffAt_subtype_iff (f := fun y : ℝ⁵ => ‖y‖⁻¹ • y)).2
      (((contDiffAt_norm ℝ y.2).inv (norm_ne_zero_iff.2 y.2)).smul contDiffAt_id).contMDiffAt
  have onSphere := smooth.codRestrict_sphere (n := 4) fun y => coe_radial y.2 ▸ (radial y).2
  exact (contMDiffAt_subtype_iff (U := U) (x := ⟨y, h⟩)).1 (onSphere.congr (fun y => Subtype.ext (coe_radial y.2)) _)

/-- The derivative of the projection kills only the radial direction. -/
private theorem exists_eq_smul_of_mfderiv_eq_zero {a : R k → ℝ⁵} {A : R k →L[ℝ] ℝ⁵} {t w : R k} (ha : HasFDerivAt a A t)
    (ne : a t ≠ 0) (zero : mfderiv 𝓘(ℝ, R k) (𝓡 4) (radial ∘ a) t w = 0) : ∃ c : ℝ, A w = c • a t := by
  have chain := mfderiv_comp t ((contMDiff_coe_sphere (n := 4) (m := 1) (radial (a t))).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_radial ne).mdifferentiableAt (by simp)).comp t ha.differentiableAt.mdifferentiableAt)
  obtain ⟨S, hS⟩ : DifferentiableAt ℝ (fun t => ‖a t‖⁻¹) t := (ha.differentiableAt.norm ℝ ne).inv (norm_ne_zero_iff.2 ne)
  have product : HasFDerivAt (Subtype.val ∘ radial ∘ a) (‖a t‖⁻¹ • A + S.smulRight (a t)) t :=
    (hS.smul ha).congr_of_eventuallyEq ((ha.continuousAt.eventually_ne ne).mono fun _ => coe_radial)
  have sum : ‖a t‖⁻¹ • A w + S w • a t = 0 := (DFunLike.congr_fun (product.hasMFDerivAt.mfderiv.symm.trans chain) w).trans
    ((congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℝ⁵) Subtype.val (radial (a t))) zero).trans (map_zero _))
  refine ⟨‖a t‖ * -S w, ?_⟩
  rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left sum, smul_inv_smul₀ (norm_ne_zero_iff.2 ne)]

/-! ## The simplex around the origin -/

/-- The linear map that takes barycentric coordinates to a 5-simplex whose centre is the origin. -/
private def position : R 6 →ₗ[ℝ] ℝ⁵ :=
  (WithLp.linearEquiv 2 ℝ (R 5)).symm.toLinearMap ∘ₗ (LinearMap.funLeft ℝ ℝ Fin.succ - LinearMap.funLeft ℝ ℝ fun _ => 0)

private theorem position_apply (x : R 6) (i : Fin 5) : position x i = x i.succ - x 0 := rfl

private theorem sub_eq_of_position_eq {x y : R 6} {c : ℝ} (h : position y = c • position x) (i j : Fin 6) :
    y i - c * x i = y j - c * x j := by
  have (i : Fin 6) : y i - c * x i = y 0 - c * x 0 := Fin.cases rfl (fun i => by
    have : y i.succ - y 0 = c * (x i.succ - x 0) := congrArg (fun z : ℝ⁵ => z i) h
    linarith) i
  rw [this i, this j]

/-- A line through the origin meets the hyperplane of a face at most once. -/
private theorem eq_of_position_eq {x y : R 6} {c : ℝ} (h : position y = c • position x) (hx : ∑ i, x i = 1)
    (hy : ∑ i, y i = 1) {j : Fin 6} (x₀ : x j = 0) (y₀ : y j = 0) : y = x := by
  obtain rfl : y = c • x := funext fun i => by simpa [x₀, y₀, sub_eq_zero] using sub_eq_of_position_eq h i j
  obtain rfl : c = 1 := by simpa [← Finset.mul_sum, hx] using hy
  exact one_smul _ _

private theorem position_ne_zero {x : R 6} (hx : ∑ i, x i = 1) : (∃ j, x j = 0) → position x ≠ 0 := by
  rintro ⟨j, x₀⟩ h
  have zero (i : Fin 6) : x i = 0 := by simpa [x₀] using sub_eq_of_position_eq (h.trans (zero_smul ℝ (position x)).symm) i j
  simp [zero] at hx

/-- Every ray from the origin meets the boundary of the simplex exactly once. -/
private theorem bijOn_radial : BijOn (radial ∘ position) (sphereModel 4) univ := by
  have ne {x} (hx : x ∈ sphereModel 4) : position x ≠ 0 := position_ne_zero hx.2.1 hx.2.2
  refine ⟨mapsTo_univ _ _, fun y hy x hx eq => ?_, fun u _ => ?_⟩
  · obtain ⟨c, pos, ray⟩ : ∃ c : ℝ, 0 ≤ c ∧ position y = c • position x := by
      refine ⟨‖position y‖ * ‖position x‖⁻¹, by positivity, ?_⟩
      rw [mul_smul, ← coe_radial (ne hx), ← show radial (position y) = radial (position x) from eq, coe_radial (ne hy),
        smul_inv_smul₀ (norm_ne_zero_iff.2 (ne hy))]
    obtain ⟨i, y₀⟩ := hy.2.2
    obtain ⟨j, x₀⟩ := hx.2.2
    have same := sub_eq_of_position_eq ray i j
    rw [x₀, y₀] at same
    exact eq_of_position_eq ray hx.2.1 hy.2.1 x₀ (by linarith [mul_nonneg pos (hx.1 i), hy.1 j])
  · let x : R 6 := toOrthant (u : ℝ⁵).ofLp
    have eq : position x = u := by ext i; simp [position_apply, x, toOrthant]
    have pos : 0 < ∑ i, x i := Fintype.sum_pos <| lt_of_le_of_ne' (toOrthant_nonneg _) fun zero =>
      ne_zero_of_mem_unit_sphere u (by rw [← eq, zero, map_zero])
    have mem : (∑ i, x i)⁻¹ • x ∈ sphereModel 4 := ⟨fun i => mul_nonneg (inv_nonneg.2 pos.le) (toOrthant_nonneg _ i),
      (Finset.mul_sum ..).symm.trans (inv_mul_cancel₀ pos.ne'),
      (exists_toOrthant_eq_zero _).imp fun _ h => mul_eq_zero_of_right _ h⟩
    refine ⟨_, mem, Subtype.ext ((coe_radial (ne mem)).trans ?_)⟩
    rw [map_smul, eq, norm_smul_of_nonneg (inv_nonneg.2 pos.le), norm_eq_of_mem_sphere, mul_one,
      inv_smul_smul₀ (inv_ne_zero pos.ne')]

/-- A plane within the hyperplane of a face is projected by an immersion. -/
private theorem immersion_of_affine {a : R k → R 6} {p : R 6} {A : R k →ₗ[ℝ] R 6} (affine : ∀ t, a t = p + A t)
    (injective : Injective a) (sum : ∀ t, ∑ i, a t i = 1) {j : Fin 6} (face : ∀ t, a t j = 0) :
    ContMDiff 𝓘(ℝ, R k) (𝓡 4) ∞ (radial ∘ position ∘ a) ∧
      ∀ t, Injective (mfderiv 𝓘(ℝ, R k) (𝓡 4) (radial ∘ position ∘ a) t) := by
  have ne (t) : position (a t) ≠ 0 := position_ne_zero (sum t) ⟨j, face t⟩
  let B : R k →L[ℝ] ℝ⁵ := (position ∘ₗ A).toContinuousLinearMap
  have eq : position ∘ a = fun t => position p + B t := funext fun t => (congrArg position (affine t)).trans (map_add ..)
  have smooth : ContDiff ℝ ∞ (position ∘ a) := eq ▸ contDiff_const.add B.contDiff
  have derivative (t) : HasFDerivAt (position ∘ a) B t := eq ▸ B.hasFDerivAt.const_add _
  refine ⟨fun t => (contMDiffAt_radial (ne t)).comp t (smooth.contMDiff t),
    fun t => (injective_iff_map_eq_zero _).2 fun (w : R k) zero => ?_⟩
  obtain ⟨c, hc : position (A w) = c • position (a t)⟩ := exists_eq_smul_of_mfderiv_eq_zero (derivative t) (ne t) zero
  have line : position (a (t + w)) = (1 + c) • position (a t) := by
    rw [add_smul, one_smul, ← hc]
    simp only [affine, map_add, add_assoc]
  exact add_eq_left.1 (injective (eq_of_position_eq line (sum _) (sum _) (face _) (face _)))

/-- So each face is projected by an immersion. -/
private theorem immersion_of_face {v : Fin (k + 1) ↪ ℕ} (face : Finset.univ.map v ∈ (simplexBoundary 5).faces) :
    ContMDiff 𝓘(ℝ, R k) (𝓡 4) ∞ ((radial ∘ position ∘ truncate 6) ∘ simplexMap v) ∧
      ∀ t, Injective (mfderiv 𝓘(ℝ, R k) (𝓡 4) ((radial ∘ position ∘ truncate 6) ∘ simplexMap v) t) := by
  obtain ⟨below, card⟩ := Finset.mem_filter.1 face
  have lt (i) : v i < 6 := Finset.mem_range.1 (Finset.mem_powerset.1 below (by simp))
  obtain ⟨j, hj, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.range 6) (card.trans_lt (by simp))
  let A : R k →ₗ[ℝ] ℕ → ℝ := Fintype.linearCombination ℝ fun i : Fin k => Pi.single (v i.succ) 1 - Pi.single (v 0) 1
  have affine (t) : simplexMap v t = Pi.single (v 0) 1 + A t := by
    simp only [A, simplexMap, Fintype.linearCombination_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Pi.single_sub]
    abel
  have coordinate (t i) : simplexMap v t (v i.succ) = t i := by simp [simplexMap, Pi.single_apply]
  have sum (t) : ∑ u : Fin 6, simplexMap v t u = 1 := by
    rw [Fin.sum_univ_eq_sum_range (simplexMap v t)]
    simp [simplexMap, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range 6), lt]
  have absent (i) : j ≠ v i := fun eq => missing (by simp [eq])
  refine immersion_of_affine (a := truncate 6 ∘ simplexMap v) (A := truncate 6 ∘ₗ A) (j := ⟨j, Finset.mem_range.1 hj⟩)
    (fun t => (congrArg (truncate 6) (affine t)).trans (map_add ..)) (fun s t eq => funext fun i => ?_) sum
    fun t => show simplexMap v t j = 0 by simp [simplexMap, absent]
  rw [← coordinate s, ← coordinate t]
  exact congrFun eq ⟨_, lt i.succ⟩

/-- **The round 4-sphere is a smoothing of the standard one.** -/
theorem isSmoothing_roundSphere : IsSmoothing 4 RoundSphere (standardSphere 4) := by
  have model : BijOn (truncate 6) (simplexBoundary 5).space (sphereModel 4) :=
    model_simplexBoundary (n := 4) ▸ verticesBelow_simplexBoundary.isPLHomeomorphism_truncate.bijOn
  refine ⟨simplexBoundary 5, radial ∘ position ∘ truncate 6, .refl _, ?_, fun k v face => ?_⟩
  · have := isCompact_iff_compactSpace.1 (simplexBoundary 5).isCompact_space
    have bijOn := bijOn_radial.comp model
    have continuous : Continuous fun x : (simplexBoundary 5).space => position (truncate 6 x) :=
      position.continuous_of_finiteDimensional.comp
        (continuous_pi fun i => (continuous_apply i.1).comp continuous_subtype_val)
    refine isHomeomorph_iff_continuous_bijective.2 ⟨continuous_iff_continuousAt.2 fun x => ?_, bijOn.injOn.injective,
      fun u => let ⟨x, hx, eq⟩ := bijOn.surjOn (mem_univ u); ⟨⟨x, hx⟩, eq⟩⟩
    obtain ⟨-, sum, zero⟩ := model.mapsTo x.2
    exact (contMDiffAt_radial (position_ne_zero sum zero)).continuousAt.tendsto.comp (continuous.tendsto x)
  · obtain ⟨smooth, injective⟩ := immersion_of_face face
    refine ⟨smooth.contMDiffOn, fun t ht => ?_⟩
    rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_cornerSimplex t ht).uniqueMDiffWithinAt (smooth.mdifferentiableAt (by simp))]
    exact injective t

end FourSphere
