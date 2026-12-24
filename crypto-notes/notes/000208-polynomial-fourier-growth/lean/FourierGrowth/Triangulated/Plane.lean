import Mathlib
/-!
# Arrows in the plane

All estimates of the proof come from looking at a sum of arrows in a well-chosen direction.
-/
noncomputable section
namespace FourierGrowth
open Real Set

/-- The unit arrow in the direction `φ`. -/
def arrow (φ : ℝ) : ℂ := Complex.exp (φ * Complex.I)

/-- How far an arrow advances in the direction `γ`. For the central charge this is the paper's Re Z_γ. -/
def along (γ : ℝ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := z.re * cos γ + z.im * sin γ
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

/-- How far an arrow reaches to the left of the direction `γ`. For the central charge this is the paper's Im Z_γ. -/
def across (γ : ℝ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := z.im * cos γ - z.re * sin γ
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

variable {α γ φ μ a b τ : ℝ} {z : ℂ} {I J : Set ℝ}

theorem along_apply : along γ z = z.re * cos γ + z.im * sin γ := rfl
theorem across_apply : across γ z = z.im * cos γ - z.re * sin γ := rfl

@[simp] theorem arrow_re : (arrow φ).re = cos φ := Complex.exp_ofReal_mul_I_re φ
@[simp] theorem arrow_im : (arrow φ).im = sin φ := Complex.exp_ofReal_mul_I_im φ
@[simp] theorem norm_arrow : ‖arrow φ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ

theorem norm_smul_arrow {r : ℝ} (nonneg : 0 ≤ r) : ‖r • arrow φ‖ = r := by
  rw [norm_smul, norm_arrow, mul_one, Real.norm_of_nonneg nonneg]

theorem arrow_add (φ ψ : ℝ) : arrow (φ + ψ) = arrow φ * arrow ψ := by simp [arrow, add_mul, Complex.exp_add]

theorem arrow_pi : arrow π = -1 := by apply Complex.ext <;> simp

@[simp] theorem along_arrow : along γ (arrow φ) = cos (φ - γ) := by simp [along_apply, cos_sub]
@[simp] theorem across_arrow : across γ (arrow φ) = sin (φ - γ) := by simp [across_apply, sin_sub]

/-- Turning the arrow is the same as turning the direction of view the other way. -/
theorem across_arrow_mul : across γ (arrow α * z) = across (γ - α) z := by
  simp [across_apply, sin_sub, cos_sub]; ring

theorem along_arrow_mul : along γ (arrow α * z) = along (γ - α) z := by
  simp [along_apply, sin_sub, cos_sub]; ring

/-- Two unit arrows with a bend of `ϑ` between them cover the distance 2 cos (ϑ/2). -/
theorem one_add_arrow (ϑ : ℝ) : 1 + arrow (-ϑ) = (2 * cos (ϑ / 2)) • arrow (-(ϑ / 2)) := by
  obtain ⟨β, rfl⟩ : ∃ β, ϑ = 2 * β := ⟨ϑ / 2, by ring⟩
  rw [show 2 * β / 2 = β by ring]
  apply Complex.ext
  · rw [Complex.smul_re]; simp [cos_two_mul]; ring
  · rw [Complex.smul_im]; simp [sin_two_mul]; ring

/-- An arrow that is to the left of `a` but not of a nearby `b`, and does not point backwards, points between them. -/
theorem exists_direction (forward : 0 ≤ along a z) (left : 0 < across a z) (right : across b z ≤ 0)
    (near : a - b < π / 2) : ∃ ψ ∈ Ioc a b, z = ‖z‖ • arrow ψ := by
  set w := arrow (-a) * z with hw
  have polar : z = ‖z‖ • arrow (a + w.arg) := by
    have back : arrow a * w = z := by
      rw [hw, ← mul_assoc, arrow, arrow, ← Complex.exp_add]; simp
    have length : ‖w‖ = ‖z‖ := by rw [hw, norm_mul, norm_arrow, one_mul]
    rw [Complex.real_smul, arrow, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, ← length,
      Complex.norm_mul_exp_arg_mul_I]
    exact back.symm
  obtain ⟨lower, upper⟩ : w.arg ∈ Icc (-(π / 2)) (π / 2) := by
    rw [Complex.arg_of_re_nonneg (by rw [along_apply] at forward; simp [hw]; linarith)]
    exact arcsin_mem_Icc _
  rw [polar, map_smul, across_arrow, smul_eq_mul] at left right
  have long : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne fun h => by simp [← h] at left
  have after : 0 < w.arg := not_le.1 fun h => left.not_ge <|
    mul_nonpos_of_nonneg_of_nonpos long.le (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  refine ⟨_, ⟨by linarith, not_lt.1 fun h => ?_⟩, polar⟩
  exact right.not_gt (mul_pos long (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))

/-- The direction of an arrow is determined, once it is known up to a half turn. -/
theorem direction_unique {r r' : ℝ} (pos : 0 < r) (pos' : 0 < r') (eq : r • arrow a = r' • arrow b)
    (near : |a - b| < π) : a = b := by
  have le {r r' a b : ℝ} (pos : 0 < r) (eq : r • arrow a = r' • arrow b) (near : a - b < π) : a ≤ b :=
    not_lt.1 fun lt => (mul_pos pos (sin_pos_of_pos_of_lt_pi (sub_pos.2 lt) near)).ne' <| by
      rw [← across_arrow, ← smul_eq_mul, ← map_smul, eq, map_smul]; simp
  exact le_antisymm (le pos eq (abs_sub_lt_iff.1 near).1) (le pos' eq.symm (abs_sub_lt_iff.1 near).2)

/-! ## Sums of arrows in a sector -/

/-- `z` is a non-empty sum of arrows of length at least `μ` whose directions lie in `I`. -/
inductive InSector (μ : ℝ) (I : Set ℝ) : ℂ → Prop
  | single {φ r : ℝ} : φ ∈ I → 0 < r → μ ≤ r → InSector μ I (r • arrow φ)
  | add {z w : ℂ} : InSector μ I z → InSector μ I w → InSector μ I (z + w)

namespace InSector
variable (h : InSector μ I z)
include h

/-- A linear function that is at least `c` on the unit arrows of the sector is at least `μ c` on the sum. -/
theorem le_functional (ℓ : ℂ →ₗ[ℝ] ℝ) {c : ℝ} (nonneg : 0 ≤ c) (bound : ∀ φ ∈ I, c ≤ ℓ (arrow φ)) :
    0 ≤ ℓ z ∧ μ * c ≤ ℓ z := by
  induction h with
  | single mem pos long =>
    rw [map_smul, smul_eq_mul]
    exact ⟨mul_nonneg pos.le (nonneg.trans (bound _ mem)), mul_le_mul long (bound _ mem) nonneg pos.le⟩
  | add _ _ hz hw => rw [map_add]; exact ⟨add_nonneg hz.1 hw.1, by linarith [hz.2, hw.1]⟩

theorem le_along (narrow : τ ≤ π / 2) (nonneg : 0 ≤ τ) (inside : I ⊆ Icc (γ - τ) (γ + τ)) :
    μ * cos τ ≤ along γ z := by
  refine (h.le_functional _ (cos_nonneg_of_mem_Icc ⟨by linarith, narrow⟩) fun φ mem => ?_).2
  rw [along_arrow, ← cos_abs (φ - γ)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    (abs_le.2 ⟨by linarith [(inside mem).1], by linarith [(inside mem).2]⟩)

theorem across_nonneg (inside : I ⊆ Icc γ (γ + π)) : 0 ≤ across γ z := by
  refine (h.le_functional _ le_rfl fun φ mem => ?_).1
  rw [across_arrow]
  exact sin_nonneg_of_nonneg_of_le_pi (by linarith [(inside mem).1]) (by linarith [(inside mem).2])

theorem across_nonpos (inside : I ⊆ Icc (γ - π) γ) : across γ z ≤ 0 := by
  have opposite := h.across_nonneg (γ := γ - π) (by rwa [sub_add_cancel])
  rwa [← across_arrow_mul, arrow_pi, neg_one_mul, map_neg, neg_nonneg] at opposite

theorem across_pos (inside : I ⊆ Ioo γ (γ + π)) : 0 < across γ z := by
  induction h with
  | single mem pos _ =>
    rw [map_smul, smul_eq_mul, across_arrow]
    exact mul_pos pos (sin_pos_of_pos_of_lt_pi (by linarith [(inside mem).1]) (by linarith [(inside mem).2]))
  | add _ _ hz hw => rw [map_add]; exact add_pos hz hw

end InSector

/-- Induction on a non-negative real quantity that drops by at least `δ` in each step. This is how the lower bound `μ`
on the length of arrows makes the processes of Section 4 stop. -/
theorem induction_on_size {X : Type*} (size : X → ℝ) {δ : ℝ} (pos : 0 < δ) {motive : X → Prop}
    (step : ∀ x, (∀ y, 0 ≤ size y → size y + δ ≤ size x → motive y) → motive x) (x : X) : motive x := by
  obtain ⟨n, bound⟩ := exists_nat_gt (size x / δ)
  rw [div_lt_iff₀ pos] at bound
  induction n generalizing x with
  | zero => exact step x fun y _ _ => by push_cast at bound; exfalso; linarith
  | succ n ih => exact step x fun y _ _ => ih y (by push_cast at bound; linarith)

end FourierGrowth
