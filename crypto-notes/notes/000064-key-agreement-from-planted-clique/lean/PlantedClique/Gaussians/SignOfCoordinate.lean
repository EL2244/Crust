import PlantedClique.Gaussians.RareEvents
import PlantedClique.Gaussians.Spheres
import CliqueToHypergraph.Signs.Basic
import Shared.LinearAlgebra.Numerical

/-!
# The sign of one coordinate of a random vector

The sign of `⟨v, c⟩` is correlated with the component of `c` along `v`. By reflection in that line, it is correlated
with no other component. This is why the parties lose only a constant factor at each node when they keep just the signs
of their numbers (Proposition 14.13).
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Matrix MeasureTheory

variable {I : Type} [Fintype I] {v : I → ℝ}

theorem sgn_mul_sgn {x y : ℝ} (nonzero : x * y ≠ 0) : sgn (0 ≤ x) * sgn (0 ≤ y) = sgn (0 ≤ x * y) := by
  obtain hx | hx := (left_ne_zero_of_mul nonzero).lt_or_gt <;>
    obtain hy | hy := (right_ne_zero_of_mul nonzero).lt_or_gt <;>
    simp [mul_nonneg_iff, hx.le, hy.le, hx.not_ge, hy.not_ge]

private theorem integrable_mul_sgn (v ξ : I → ℝ) : Integrable (fun g => g ⬝ᵥ ξ * sgn (0 ≤ v ⬝ᵥ g)) (stdGaussian I) :=
  .mul_bounded (by integrable_by_growth) (by fun_prop) fun _ => (abs_sgn _).le

/-- Some rotation fixes the unit vector `v`, and reflects `ξ` in the line through `v`. -/
private theorem exists_reflection_in_line [DecidableEq I] (hv : l2Norm v = 1) (ξ : I → ℝ) :
    ∃ R : Matrix I I ℝ, R * Rᵀ = 1 ∧ Rᵀ *ᵥ v = v ∧ Rᵀ *ᵥ ξ = (2 * v ⬝ᵥ ξ) • v - ξ := by
  have same : l2Norm ξ = l2Norm ((2 * v ⬝ᵥ ξ) • v - ξ) := by
    rw [← sq_eq_sq₀ (l2Norm_nonneg _) (l2Norm_nonneg _)]
    simp only [l2Norm_sub_sq_real, l2Norm_real_smul, hv, smul_dotProduct, smul_eq_mul, mul_one, sq_abs]
    ring
  obtain ⟨R, hR, reflects, fixes⟩ := exists_reflection same
  have fixed : R *ᵥ v = v := fixes v (by simp [sub_dotProduct, dotProduct_self_of_unit hv, dotProduct_comm ξ, two_mul])
  exact ⟨R, mul_eq_one_comm.1 hR, by simpa only [fixed] using transpose_orthonormal_mulVec hR v, reflects⟩

/-- For a Gaussian vector, the correlation is the mean absolute value of one coordinate. -/
theorem ex_gaussian_mul_sgn (hv : l2Norm v = 1) (ξ : I → ℝ) :
    ((gaussian I).ex fun g => g ⬝ᵥ ξ * sgn (0 ≤ v ⬝ᵥ g)) = 2 / √(2 * Real.pi) * v ⬝ᵥ ξ := by
  classical
  let φ (g : I → ℝ) : ℝ := g ⬝ᵥ ξ * sgn (0 ≤ v ⬝ᵥ g)
  obtain ⟨R, hR, fixed, reflects⟩ := exists_reflection_in_line hv ξ
  -- In the sum of `φ g` and `φ (R g)`, only the component along `v` is left.
  have reflected (g : I → ℝ) : φ (R *ᵥ g) = 2 * v ⬝ᵥ ξ * |v ⬝ᵥ g| - φ g := by
    simp only [φ, dotProduct_comm _ ξ, ← adjoint_dotProduct, reflects, fixed, sub_dotProduct, smul_dotProduct]
    obtain h | h := le_or_gt 0 (v ⬝ᵥ g)
    · simp [h, abs_of_nonneg h]
    · simp [h.not_ge, abs_of_neg h]; ring
  have same : (gaussian I).ex φ = 2 * v ⬝ᵥ ξ * (2 / √(2 * Real.pi)) - (gaussian I).ex φ :=
    calc _ = (gaussian I).ex fun g => φ (R *ᵥ g) := by
          rw [← (gaussian I).ex_map (f := (R *ᵥ ·)), gaussian_map_orthonormal_rows hR]
      _ = 2 * v ⬝ᵥ ξ * ((gaussian I).ex fun g => |v ⬝ᵥ g|) - (gaussian I).ex φ := by
          simp only [reflected, Random.ex, toMeasure_gaussian]
          rw [integral_sub (by integrable_by_growth) (integrable_mul_sgn v ξ), integral_const_mul]
      _ = _ := by simp only [ex_gaussian_dotProduct v (|·|), hv, one_mul, integral_abs_stdNormal]
  linarith

/-- The sign does not depend on the length, so on the sphere the correlation is smaller by the mean length of a Gaussian
vector. -/
private theorem ex_length_mul (hv : l2Norm v = 1) (ξ : I → ℝ) :
    (gaussian I).ex l2Norm * ((sphere I).ex fun c => c ⬝ᵥ ξ * sgn (0 ≤ v ⬝ᵥ c)) = 2 / √(2 * Real.pi) * v ⬝ᵥ ξ := by
  have integrable : Integrable _ (gaussian I).toMeasure := integrable_mul_sgn v ξ
  rw [← ex_gaussian_mul_sgn hv, ← Random.ex_mul_const]
  rw [gaussian_eq_bind_sphere] at integrable
  conv_rhs => rw [gaussian_eq_bind_sphere]
  rw [Random.ex_bind _ integrable]
  refine Random.ex_congr _ fun g => ?_
  rw [Random.ex_map _, ← Random.ex_const_mul]
  obtain zero | pos := (l2Norm_nonneg g).eq_or_lt
  · simp [← zero]
  · simp [mul_nonneg_iff_of_pos_left pos, mul_assoc]

/-- For a uniform unit vector of dimension `d`, the correlation is at least `1 / (2 √d)`. -/
theorem ex_sphere_mul_sgn (I : Type) [Fintype I] [Nonempty I] : ∃ a : ℝ, 1 / 2 ≤ a * √(Fintype.card I) ∧
    ∀ v ξ : I → ℝ, l2Norm v = 1 → ((sphere I).ex fun c => c ⬝ᵥ ξ * sgn (0 ≤ v ⬝ᵥ c)) = a * v ⬝ᵥ ξ := by
  classical
  have half : 1 / 2 ≤ 2 / √(2 * Real.pi) := by numerical
  -- The mean length of a Gaussian vector is at most `√d`, and it is not zero.
  have square := (gaussian_length I).mono (Real.sq_sqrt (Nat.cast_nonneg _)).ge
  have short : (gaussian I).ex l2Norm ≤ √(Fintype.card I) := le_of_abs_le (square.of_sq (by positivity)).abs_ex_le
  have pos : 0 < (gaussian I).ex l2Norm := ((gaussian I).ex_nonneg l2Norm_nonneg).lt_of_ne fun zero => by
    obtain ⟨v, hv⟩ : ∃ v : I → ℝ, l2Norm v = 1 := ⟨Pi.single (Classical.arbitrary I) 1, by simp⟩
    have same := ex_length_mul hv v
    rw [← zero, dotProduct_self_of_unit hv] at same
    linarith
  refine ⟨2 / √(2 * Real.pi) / (gaussian I).ex l2Norm, ?_, fun v ξ hv => ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ pos]
    gcongr
  · rw [div_mul_eq_mul_div, ← ex_length_mul hv, mul_div_cancel_left₀ _ pos.ne']

end PlantedClique
