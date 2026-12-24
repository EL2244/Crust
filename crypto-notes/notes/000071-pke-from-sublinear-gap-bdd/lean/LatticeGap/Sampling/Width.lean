import LatticeGap.Definitions.Scheme
import Shared.Complexity.PolyTime
import Shared.LinearAlgebra.Logb
/-!
# Widths that a machine can work with

The widths in the paper are irrational, but each belongs to a Gaussian whose variance is the square root of a rational.
-/
noncomputable section
namespace LatticeGap
open Complexity Real

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {w : α → ℝ} {n q : α → ℕ} {r : α → ℚ}

/-- The square of the variance of the Gaussian of width `w a` is a rational that can be computed from the code
`e a`. -/
def PWidth (e : α → Tree) (w : α → ℝ) : Prop := ∃ r : α → ℚ, BTime e r ∧ ∀ a, 0 ≤ w a ∧ (w a ^ 2 / (2 * π)) ^ 2 = r a

theorem PWidth.pull (h : PWidth e w) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PWidth e' fun a => w (φ a) :=
  let ⟨r, hr, eq⟩ := h
  ⟨fun a => r (φ a), hr.pull φ hφ, fun a => eq (φ a)⟩

theorem PWidth.congr {w' : α → ℝ} (h : PWidth e w) (eq : ∀ a, w' a = w a) : PWidth e w' := (funext eq : w' = w) ▸ h

theorem PWidth.nonneg (h : PWidth e w) (a : α) : 0 ≤ w a :=
  let ⟨_, _, eq⟩ := h
  (eq a).1

theorem PWidth.mul_sqrt (h : PWidth e w) (hr : BTime e r) : PWidth e fun a => w a * √(r a : ℝ) := by
  obtain ⟨s, hs, eq⟩ := h
  refine ⟨fun a => s a * max (r a) 0 ^ 2, by polytime, fun a => ⟨mul_nonneg (eq a).1 (sqrt_nonneg _), ?_⟩⟩
  push_cast
  rw [← sq_sqrt', ← (eq a).2]
  ring

theorem PWidth.nat_mul (h : PWidth e w) (hq : BTime e q) : PWidth e fun a => q a * w a :=
  (h.mul_sqrt (r := fun a => (q a : ℚ) ^ 2) (by polytime)).congr fun a => by
    rw [Rat.cast_pow, Rat.cast_natCast, sqrt_sq (Nat.cast_nonneg _), mul_comm]

theorem PWidth.div_sqrt (h : PWidth e w) (hq : BTime e q) : PWidth e fun a => w a / √(q a : ℝ) :=
  (h.mul_sqrt hq.natCastRat.invRat).congr fun a => by rw [Rat.cast_inv, Rat.cast_natCast, sqrt_inv, div_eq_mul_inv]

/-- The standard deviation is the fourth root of a rational that can be computed. -/
private theorem PWidth.deviation (h : PWidth e w) : ∃ r : α → ℚ, BTime e r ∧ ∀ a, (w a / √(2 * π)) ^ 4 = r a :=
  let ⟨r, hr, eq⟩ := h
  ⟨r, hr, fun a => by rw [pow_mul _ 2 2, div_pow, sq_sqrt (by linarith [pi_pos]), (eq a).2]⟩

/-- The integer part of the standard deviation. -/
theorem PWidth.floor (h : PWidth e w) : BTime e fun a => ⌊w a / √(2 * π)⌋₊ := by
  obtain ⟨r, hr, eq⟩ := h.deviation
  have test (a : α) (x : ℕ) : x ≤ ⌊w a / √(2 * π)⌋₊ ↔ (x : ℚ) ^ 4 ≤ r a := by
    have nonneg := div_nonneg (h.nonneg a) (sqrt_nonneg (2 * π))
    rw [Nat.le_floor_iff nonneg, ← pow_le_pow_iff_left₀ (Nat.cast_nonneg x) nonneg (n := 4) (by norm_num), eq]
    norm_cast
  refine .of_pdec_le (m := fun a => ⌊r a⌋.toNat) (PDec.congr (by polytime) fun x => test x.1 x.2.val) (by polytime)
    fun a => ?_
  have le := (test a _).1 le_rfl
  generalize ⌊w a / √(2 * π)⌋₊ = x at le
  have : ((x ^ 4 : ℕ) : ℤ) ≤ ⌊r a⌋ := Int.le_floor.2 (by exact_mod_cast le)
  have := Nat.le_self_pow (n := 4) (by norm_num) x
  omega

/-- A factor that makes the standard deviation at least 1, unless it is 0. -/
theorem PWidth.exists_scale (h : PWidth e w) :
    ∃ K : α → ℕ, BTime e K ∧ ∀ a, 0 < K a ∧ (w a = 0 ∨ 1 ≤ K a * (w a / √(2 * π))) := by
  obtain ⟨r, hr, eq⟩ := h.deviation
  refine ⟨fun a => (r a).den, hr.ratDen, fun a => ⟨(r a).den_pos, (h.nonneg a).eq_or_lt.imp Eq.symm fun pos => ?_⟩⟩
  have pos : 0 < w a / √(2 * π) := div_pos pos (sqrt_pos.2 (by linarith [pi_pos]))
  have fourth := eq a
  generalize w a / √(2 * π) = σ at pos fourth
  rcases le_total 1 σ with large | small
  · exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (r a).den_pos) large
  have num : 0 < (r a).num := Rat.num_pos.2 (by exact_mod_cast fourth ▸ pow_pos pos 4)
  calc (1 : ℝ) ≤ (r a).num := by exact_mod_cast num
    _ = (r a).den * σ ^ 4 := by rw [fourth, mul_comm]; exact_mod_cast (Rat.mul_den_eq_num (r a)).symm
    _ ≤ (r a).den * σ := mul_le_mul_of_nonneg_left (pow_le_of_le_one pos.le small (by norm_num)) (Nat.cast_nonneg _)

theorem side_eq_clog (n : ℕ) : side n = n + Nat.clog 2 (n ^ 3) := by
  rw [side, ← natCeil_logb_natCast]
  push_cast
  rw [logb_pow, Nat.cast_ofNat]

@[ptime] theorem ptime_side (hn : PTime e n) : PTime e fun a => side (n a) := by
  simp only [side_eq_clog]
  polytime

@[ptime] theorem pwidth_width (hn : PTime e n) (hq : BTime e q) : PWidth e fun a => width (n a) (q a) := by
  refine ⟨fun a => 9 / 625 * (q a : ℚ) ^ 2 / (2 * side (n a)), by polytime,
    fun a => ⟨by unfold width; positivity, ?_⟩⟩
  have pos := pi_pos
  have root : (((2 * side (n a) : ℝ) ^ (-1 / 4 : ℝ)) ^ 2) ^ 2 = (2 * side (n a) : ℝ)⁻¹ := by
    rw [← pow_mul, ← rpow_natCast, ← rpow_mul (by positivity), ← rpow_neg_one]
    norm_num
  push_cast
  rw [width, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity), div_eq_mul_inv _ (2 * side (n a) : ℝ),
    ← root]
  field_simp
  ring

end LatticeGap
