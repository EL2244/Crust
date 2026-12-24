import DualDistance.Background.InformationSets
import DualDistance.Explicit.Plane
import DualDistance.Interpolation

/-!
# The multipliers of the explicit system

The multipliers of the plane take arbitrary values on almost `3/16` of the positions, but cannot tell apart the
equations over one position. Proposition 4.2 gives functions of very low weight that take arbitrary values over one
position. The products of the two kinds take arbitrary values on almost `3/16` of all the equations.
-/

noncomputable section
namespace DualDistance
open Finset

/-- The functions on the equations whose restriction to every star lies in `C`. -/
def CosetSystem.tannerCode {ι U G F : Type} [Group U] [Group G] [Field F] {σ : ι → U →* G} (S : CosetSystem σ)
    (C : LinearCode F U) : LinearCode F (Fin S.M) where
  carrier := {β | ∀ d g, (fun p => β (S.equation.symm (g * σ d p))) ∈ C}
  zero_mem' _ _ := C.zero_mem
  add_mem' h h' d g := C.add_mem (h d g) (h' d g)
  smul_mem' a _ h d g := C.smul_mem a (h d g)

namespace Explicit
variable {F : Type} {r m : ℕ} [Field F] [Fintype F] [SquareField F r] (S : Unrolled F r m)

/-- The space `𝓑_c` of functions that have weight at most `r c + 3 r (r + 1)` on every star. -/
def lowWeight (c : ℕ) : LinearCode F (Fin S.M) := S.tannerCode (Curve.weight F r (r * c + 3 * r * (r + 1)))

variable [DecidableEq F] in
/-- If the multipliers of the plane take all values on a set of positions, then `𝓑_c` takes all values over that set. -/
theorem freeOn_lowWeight {c : ℕ} {A : Finset (Fin 2 → F)} (free : FreeOn (planeMultipliers F r c) A) :
    FreeOn (lowWeight S c) {e | position (S.equation e) ∈ A} := by
  intro values
  obtain ⟨f, over_zero, low⟩ :=
    (steps F r (Truncated.z F m)).interpolate (Function.extend matrix (values ∘ S.equation.symm) 0)
  choose p p_mem p_values using fun a => free fun x => if x = a then 1 else 0
  let β (a : Fin 2 → F) (g : group F r m) : F := p a (position g) * f (matrix g) (position g - a)
  refine ⟨∑ a ∈ A, β a ∘ S.equation, Submodule.sum_mem _ fun a _ d g => ?_, fun e he => ?_⟩
  · simp only [Function.comp, Equiv.apply_symm_apply, β, position_mul, position_move, map_mul, matrix_move,
      add_sub_right_comm]
    exact (Curve.weight F r).mul_mem_of_le (p_mem a d (position g))
      (low (matrix g) (position g - a) _ (isDirection _ d)) (by simp)
  · have he : position (S.equation e) ∈ A := by simpa using he
    simp [β, p_values _ _ he, he, over_zero, matrix_injective.extend_apply]

/-- **Proposition 5.2.** For even `c ≤ q / 2`, the dimension of `𝓑_c` is at least `(3/4) (c / q)² M`. -/
theorem le_dim_lowWeight {c : ℕ} (even : Even c) (hc : 2 * c ≤ r ^ 2) :
    3 / 4 * (c / r ^ 2 : ℝ) ^ 2 * S.M ≤ (lowWeight S c).dim := by
  classical
  obtain ⟨b, rfl⟩ := even.two_dvd
  obtain ⟨A, -, card_A, free⟩ := exists_freeOn (planeMultipliers F r (2 * b)) univ
  have positions : 3 * b ^ 2 ≤ #A := by rw [card_A, dimOn_univ]; exact le_dim_planeMultipliers (by omega)
  have equations : #{g : group F r m | position g ∈ A} ≤ (lowWeight S (2 * b)).dim := by
    rw [← dimOn_univ, card_filter, ← S.equation.sum_comp, ← card_filter]
    exact (freeOn_lowWeight S free).card_le_dimOn (subset_univ _)
  have : 3 * b ^ 2 * S.M ≤ (lowWeight S (2 * b)).dim * (r ^ 2) ^ 2 := calc
    _ ≤ #A * Nat.card (group F r m) := Nat.mul_le_mul positions S.M_eq.le
    _ ≤ _ := (card_position_mem A).ge.trans (Nat.mul_le_mul_right _ equations)
  have hr : (0 : ℝ) < r := by have := SquareField.two_le F; positivity
  rw [show 3 / 4 * ((2 * b : ℕ) / r ^ 2 : ℝ) ^ 2 * S.M = 3 * b ^ 2 * S.M / (r ^ 2) ^ 2 by push_cast; ring,
    div_le_iff₀ (by positivity)]
  exact_mod_cast this

end Explicit
end DualDistance
