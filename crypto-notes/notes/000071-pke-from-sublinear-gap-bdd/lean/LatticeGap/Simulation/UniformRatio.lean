import LatticeGap.Simulation.Threshold
import LatticeGap.Simulation.Fourier
import LatticeGap.Gaussian.Basis
import LatticeGap.Statements
/-!
# The ratio of two matrices of Gaussian dual vectors is uniform

This is the paper's main observation in its plainest form: Lemma 11.1 for exact Gaussians, with no target and no noise.
-/
noncomputable section
namespace LatticeGap
open Filter Matrix Real
open scoped RealInnerProductSpace

variable {n N q : ℕ} {B : Fin n → Space N} {s : ℝ}

/-! ## The dual lattice in coordinates -/

/-- The dual vector with the coordinates `u` in the dual basis. -/
def dualPoint (B : Fin n → Space N) (u : Fin n → ℤ) : Space N := ∑ i, ((gram ℝ B)⁻¹ *ᵥ ofInt u) i • B i

private theorem inner_sum_smul (x : Fin n → ℝ) (j : Fin n) : ⟪∑ i, x i • B i, B j⟫ = (gram ℝ B *ᵥ x) j := by
  simp [real_inner_comm (B j), inner_sum, inner_smul_right, mulVec, dotProduct, mul_comm]

/-- The dual lattice, spelled out. -/
theorem mem_dual {L : Submodule ℤ (Space N)} {v : Space N} :
    v ∈ dual L ↔ v ∈ Submodule.span ℝ (L : Set (Space N)) ∧ ∀ y ∈ L, ∃ z : ℤ, z = ⟪v, y⟫ := by
  simp [dual, LinearMap.BilinForm.mem_dualSubmodule]

section
variable (hB : LinearIndependent ℝ B)
include hB

private theorem isUnit_det_gram : IsUnit (gram ℝ B).det := (det_gram_ne_zero_iff_linearIndependent.2 hB).isUnit

private theorem gram_cancel (x : Fin n → ℝ) : gram ℝ B *ᵥ (gram ℝ B)⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_gram hB), one_mulVec]

theorem inner_dualPoint (u : Fin n → ℤ) (j : Fin n) : ⟪dualPoint B u, B j⟫ = u j := by
  rw [dualPoint, inner_sum_smul, gram_cancel hB, ofInt_apply]

theorem mem_dual_iff {v : Space N} : v ∈ dual (lattice B) ↔ ∃ u, dualPoint B u = v := by
  rw [mem_dual, lattice, Submodule.span_span_of_tower, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨⟨x, rfl⟩, integral⟩
    choose u hu using fun j => integral (B j) (Submodule.subset_span ⟨j, rfl⟩)
    have eq : ofInt u = gram ℝ B *ᵥ x := funext fun j => (hu j).trans (inner_sum_smul x j)
    exact ⟨u, by rw [dualPoint, eq, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_gram hB), one_mulVec]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨⟨_, rfl⟩, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := mem_lattice.1 hy
    exact ⟨∑ i, z i * u i, by simp [latticePoint, inner_sum, inner_smul_right, inner_dualPoint hB]⟩

theorem rho_dualPoint (hs : 0 < s) (u : Fin n → ℤ) :
    rho s (dualPoint B u) = weight (s ^ 2 • gram ℝ B)⁻¹ (ofInt u) := by
  have inverse : (s ^ 2 • gram ℝ B)⁻¹ = (s ^ 2)⁻¹ • (gram ℝ B)⁻¹ := inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ (isUnit_det_gram hB), smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  rw [dualPoint, rho_eq_weight, inverse, weight, weight, quad_smul_left, quad_smul_left, quad, quad,
    gram_cancel hB, dotProduct_comm]

theorem mass_dual (hs : 0 < s) (P : Space N → Prop) [DecidablePred P] : mass s {v ∈ dual (lattice B) | P v} =
    ∑' u, if P (dualPoint B u) then weight (s ^ 2 • gram ℝ B)⁻¹ (ofInt u) else 0 := by
  have injective : Function.Injective (dualPoint B) := fun u v h => funext fun j =>
    Int.cast_injective (α := ℝ) (by rw [← inner_dualPoint hB, ← inner_dualPoint hB, h])
  rw [mass, tsum_subtype, ← injective.tsum_eq fun v hv => (mem_dual_iff hB).1 (Set.mem_of_indicator_ne_zero hv).1]
  refine tsum_congr fun u => ?_
  by_cases h : P (dualPoint B u) <;> simp [h, (mem_dual_iff hB).2 ⟨u, rfl⟩, rho_dualPoint hB hs]

/-- The dual Gaussian in coordinates. -/
theorem isDualGaussian_iff (hs : 0 < s) {μ : Law (Fin n → ZMod q)} : IsDualGaussian B s μ ↔
    ∀ c, μ.mass c = classMass (s ^ 2 • gram ℝ B)⁻¹ c / theta (s ^ 2 • gram ℝ B)⁻¹ := by
  have whole : mass s (dual (lattice B) : Set (Space N)) = theta (s ^ 2 • gram ℝ B)⁻¹ := by
    simpa [theta] using mass_dual hB hs fun _ => True
  simp only [IsDualGaussian, whole, mass_dual hB hs, inner_dualPoint hB, Int.floor_intCast, classMass, funext_iff,
    ofInt_apply, theta]

/-- The discrete Gaussian lies below its density, because the density sums to at least 1. -/
theorem exists_isDualGaussian [NeZero q] (hs : 0 < s) : ∃ μ : Law (Fin n → ZMod q), IsDualGaussian B s μ ∧
    ∀ c, μ.mass c ≤ fold (fun u => density (s ^ 2 • gram ℝ B) (ofInt u)) c := by
  have hS := (posDef_gram_of_linearIndependent hB).smul (pow_pos hs 2)
  simp only [isDualGaussian_iff hB hs]
  generalize s ^ 2 • gram ℝ B = S at hS
  have det : 0 < √S.det := sqrt_pos.2 hS.det_pos
  have heavy : √S.det ≤ theta S⁻¹ := (one_le_div det).1 ((one_le_theta hS).trans_eq (theta_eq_dual hS))
  have pos := det.trans_le heavy
  refine ⟨.ofMass (fun c => classMass S⁻¹ c / theta S⁻¹) (fun c => div_nonneg (classMass_nonneg _ c) pos.le)
    (by rw [← Finset.sum_div, sum_classMass_eq_theta hS.inv, div_self pos.ne']), fun c => ?_, fun c => ?_⟩
  · rw [Law.mass_ofMass]
  · rw [Law.mass_ofMass]
    refine (div_le_div_of_nonneg_left (classMass_nonneg _ c) det heavy).trans_eq ?_
    rw [classMass, ← tsum_div_const]
    exact tsum_congr fun u => by split_ifs <;> simp [density]

end

/-- A Gaussian vector is a spread sample with no error. -/
theorem isSpread_of_le_fold [NeZero q] {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {μ : Law (Fin n → ZMod q)}
    (below : ∀ c, μ.mass c ≤ fold (fun u => density S (ofInt u)) c) :
    IsSpread (μ.map fun v => (v, ())) (classMass (((q : ℝ) ^ 2)⁻¹ • S)) (.pure ()) :=
  ⟨fun c _ => fold (fun u => density S (ofInt u)) c, fun c _ => (μ.pr_mono fun _ => congrArg Prod.fst).trans (below c),
    fun y _ => norm_sum_fold_le (by simpa using summable_density_shift hS 0) fun φ => by
      simpa [Law.mass] using (le_abs_self _).trans (abs_tsum_density_mul_cosWave_le hS 0 y φ)⟩

theorem ratio_is_uniform : RatioIsUniform := by
  filter_upwards [hasUniformRatio_of_isSpread] with n uniform q _ prime large N B hB smooth s wide
  classical
  have := Fact.mk prime
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 prime.pos
  have hs : 0 < s := lt_of_lt_of_le (by positivity) wide
  have hG := posDef_gram_of_linearIndependent hB
  obtain ⟨μ, gaussian, below⟩ := exists_isDualGaussian (q := q) hB hs
  have spread : IsSpread (μ.map fun v => (v, ())) (profile (gram ℝ B) 1) (.pure ()) := by
    have hS := hG.smul (pow_pos hs 2)
    refine (isSpread_of_le_fold hS below).mono fun y => le_trans ?_
      (le_mul_of_one_le_left (classMass_nonneg _ y) (le_add_of_nonneg_right (by positivity)))
    refine classMass_le_classMass (hS.smul (by positivity)) (hG.smul (by positivity)) (fun v => ?_) y
    have square := pow_le_pow_left₀ (by positivity) wide 2
    rw [div_pow, sq_sqrt hq.le] at square
    rw [smul_smul, quad_smul_left, quad_smul_left]
    refine mul_le_mul_of_nonneg_right ?_ (quad_nonneg hG v)
    exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left square (by positivity))
  have close := (uniform q large _ hG (mass_one_lattice hB ▸ smooth) _ _ _ spread).close
    (real := fun A V₁ V₂ => .pure (if ∃ A : Mat n q, V₁.1 + A * V₂.1 = 0 then some A else none))
    (ideal := fun A _ _ => .pure (some A)) le_rfl fun A _ _ _ related => .of_eq (by rw [ite_eq_left ⟨A, related⟩]) le_rfl
  have eq (V₁ V₂ : Matrix (Fin (side n)) (Fin n) (ZMod q)) : ratio V₁ V₂ =
      ((unif (Mat n q)).cond fun A => V₁ + A * V₂ = 0).bind fun A =>
        .pure (if ∃ A : Mat n q, V₁ + A * V₂ = 0 then some A else none) := by
    unfold ratio
    split_ifs
    exacts [rfl, (Law.bind_const _ _).symm]
  simp only [Law.bind_const, block, Law.iid, Law.pi_map] at close
  simp only [eq]
  exact ⟨μ, gaussian, close.mono (le_of_eq (by ring))⟩

end LatticeGap
