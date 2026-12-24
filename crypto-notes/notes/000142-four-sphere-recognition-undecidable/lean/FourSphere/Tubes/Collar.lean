import FourSphere.Tubes.Basic

/-!
# The collar of a cube

The shell `1 ≤ ‖y‖ ≤ 2` is the product of the unit sphere and an interval. Radial projection is not piecewise linear, so
we push the sphere out one coordinate at a time: the sphere of radius `t` is reached by stretching both ends of `[-1, 1]`.
-/
noncomputable section

namespace FourSphere

open Set

variable {n : ℕ} {t : ℝ} {x y : R n}

/-- The point at radius `t` over the point `x` of the unit sphere. -/
def collar (x : R n) (t : ℝ) : R n := fun j => x j + max 0 (x j - 2 + t) + min 0 (x j + 2 - t)

/-- The point of the unit sphere under the point `y` of the shell. -/
def collarBase (y : R n) : R n := fun j => y j - max 0 (y j - 2 + ‖y‖) / 2 - min 0 (y j + 2 - ‖y‖) / 2

/-- A positive norm is the largest absolute value of a coordinate. -/
theorem norm_eq_iff (pos : 0 < t) : ‖x‖ = t ↔ (∀ j, |x j| ≤ t) ∧ ∃ j, t ≤ |x j| := by
  rw [le_antisymm_iff, pi_norm_le_iff_of_nonneg pos.le, ← not_lt, pi_norm_lt_iff pos]
  simp

theorem norm_collar (hx : ‖x‖ = 1) (ht : t ∈ Icc (1 : ℝ) 2) : ‖collar x t‖ = t := by
  obtain ⟨le, j, ge⟩ := (norm_eq_iff one_pos).1 hx
  obtain ⟨_, _⟩ := ht
  refine (norm_eq_iff (by linarith)).2 ⟨fun j => ?_, j, ?_⟩
  · have := le j
    simp only [collar, abs_le] at *; grind
  · simp only [collar, le_abs] at *; grind

theorem norm_collarBase (hy : ‖y‖ ∈ Icc (1 : ℝ) 2) : ‖collarBase y‖ = 1 := by
  obtain ⟨_, _⟩ := hy
  obtain ⟨le, j, ge⟩ := (norm_eq_iff (x := y) (t := ‖y‖) (by linarith)).1 rfl
  refine (norm_eq_iff one_pos).2 ⟨fun j => ?_, j, ?_⟩
  · have := le j
    simp only [collarBase, abs_le] at *; grind
  · simp only [collarBase, le_abs] at *; grind

theorem collarBase_collar (hx : ‖x‖ = 1) (ht : t ∈ Icc (1 : ℝ) 2) : collarBase (collar x t) = x := by
  funext j
  rw [collarBase, norm_collar hx ht]
  obtain ⟨_, _⟩ := ht
  simp only [collar]; grind

theorem collar_collarBase (hy : ‖y‖ ∈ Icc (1 : ℝ) 2) : collar (collarBase y) ‖y‖ = y := by
  funext j
  obtain ⟨_, _⟩ := hy
  simp only [collar, collarBase]; grind

theorem collar_one (hx : ‖x‖ = 1) : collar x 1 = x := by
  funext j
  have := abs_le.1 (((norm_eq_iff one_pos).1 hx).1 j)
  simp only [collar]; grind

theorem collarBase_eq (hx : ‖x‖ = 1) : collarBase x = x := by
  simpa only [collar_one hx] using collarBase_collar hx ⟨le_rfl, one_le_two⟩

@[fun_prop] theorem continuous_collar {X : Type} [TopologicalSpace X] {x : X → R n} {t : X → ℝ} (hx : Continuous x)
    (ht : Continuous t) : Continuous fun a => collar (x a) (t a) :=
  continuous_pi fun j => by have := (continuous_apply j).comp hx; unfold collar; fun_prop

@[fun_prop] theorem continuous_collarBase : Continuous (collarBase (n := n)) :=
  continuous_pi fun j => by unfold collarBase; fun_prop

end FourSphere
