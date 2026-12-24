import AffineExtractors.Pattern.Shape

/-!
# The layout of the circle

The circle of `n` conjugates is cut into stretches of length `g`.

* `[0, 4g)` holds the main switches `y 0`, `y 1`, `y 3` of the `s` surviving rotations.
* `[4g, 5g)` holds the switches of their alternatives.
* `[5g, (R + 5) g)` holds the alternatives, with one block for each of the `R` classes.
* `[(R + 5) g, n)` is the wide gap, of length from `7g` to `8g`.

All but the blocks of alternatives make up one short arc, and only there are conjugates set to zero.
-/

namespace AffineExtractors

open Finset

variable {n T R g s : ℕ}

/-- The arc `J`. -/
def arc (n R g : ℕ) : Finset ℕ := {j ∈ range n | j < 5 * g ∨ (R + 5) * g ≤ j}

/-- What the proof uses about the length `g` of a block and the number `s` of survivors. -/
structure Layout (n T R g s : ℕ) : Prop extends Admissible n T R where
  gap_ge : (R + 5) * g + 7 * g ≤ n
  gap_lt : n < (R + 5) * g + 8 * g
  pos : 0 < s
  fit : spacing T R * s ≤ g

namespace Admissible

theorem two_le_degree (h : Admissible n T R) : 2 ≤ R :=
  le_trans (Nat.mul_le_mul (n₁ := 2) (m₁ := 1) (by have := h.three_le; omega) T.succ_pos) h.le_degree

theorem degree_pos (h : Admissible n T R) : 0 < R := Nat.zero_lt_of_lt h.two_le_degree

theorem le_spacing (h : Admissible n T R) : 9 * R ≤ spacing T R :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 3 h.three_le) (le_leaves R)

theorem layout (h : Admissible n T R) (pos : 0 < copies n T R) : Layout n T R (n / (R + 12)) (copies n T R) := by
  have fit : spacing T R * copies n T R ≤ n / (R + 12) := Nat.mul_div_le _ _
  have long := (h.le_spacing.trans (Nat.le_mul_of_pos_right _ pos)).trans fit
  have := h.two_le_degree
  have := Nat.div_add_mod n (R + 12)
  have := Nat.mod_lt n (show 0 < R + 12 by omega)
  exact ⟨h, by linarith [Nat.zero_le (n % (R + 12))], by linarith, pos, fit⟩

end Admissible

namespace Layout

theorem spacing_le (h : Layout n T R g s) : spacing T R ≤ g := (Nat.le_mul_of_pos_right _ h.pos).trans h.fit

theorem lt_spacing (h : Layout n T R g s) : 6 < spacing T R := by
  have := h.le_spacing
  have := h.two_le_degree
  omega

/-- Survivor number `u` is the rotation by `λ u`, and it stays within the blocks. -/
theorem survivor_le (h : Layout n T R g s) {u : ℕ} (hu : u < s) : spacing T R * u + spacing T R ≤ g :=
  (Nat.mul_le_mul_left _ hu).trans h.fit

/-- Different survivors are more than 6 apart. -/
theorem same_survivor (h : Layout n T R g s) {u v a b : ℕ} (eq : spacing T R * u + a = spacing T R * v + b) (ha : a ≤ 6)
    (hb : b ≤ 6) : u = v := by
  have lt := h.lt_spacing
  simpa only [Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.div_eq_of_lt (ha.trans_lt lt),
    Nat.div_eq_of_lt (hb.trans_lt lt), add_zero] using congrArg (· / spacing T R) eq

end Layout

end AffineExtractors
