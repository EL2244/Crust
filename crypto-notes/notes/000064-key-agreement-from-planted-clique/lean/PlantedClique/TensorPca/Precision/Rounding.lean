import PlantedClique.TensorPca.Precision.Coupling
import PlantedClique.Machines.Probabilities
import PlantedClique.Signs.Definitions

/-!
# Rounding at random

A number is rounded up or down at random, with probabilities that keep its mean. This serves the same purpose as the
randomly shifted grids of Construction 14.15: numbers that are much closer than the mesh have nearly the same rounding
(`close_rounded`). It is the only kind of rounding in a run.
-/

noncomputable section

namespace PlantedClique.Pca

open Complexity Cryptography Finset

/-! ## Rounding to an integer -/

/-- The number `y`, rounded up with a probability that is its fractional part, and otherwise rounded down. -/
def roundRandomly (y : ℝ) : Law ℤ := (coin (Int.fract y)).map fun up => ⌊y⌋ + if up then 1 else 0

/-- One formula holds on the whole interval from `j` to `j + 1`, with both its ends. -/
theorem roundRandomly_eq {y : ℝ} {j : ℤ} (low : j ≤ y) (high : y ≤ j + 1) :
    roundRandomly y = (coin (y - j)).map fun up => j + if up then 1 else 0 := by
  obtain rfl | lt := high.eq_or_lt
  · simp [roundRandomly, coin_zero, coin_one]
  · rw [roundRandomly, Int.fract, Int.floor_eq_iff.2 ⟨low, lt⟩]

/-- The statistical distance between two roundings is at most the distance between the two numbers. -/
theorem close_roundRandomly (y y' : ℝ) : Close |y - y'| (roundRandomly y) (roundRandomly y') := by
  wlog le : y ≤ y' generalizing y y'
  · exact abs_sub_comm y' y ▸ (this y' y (le_of_not_ge le)).symm
  have cell {a b : ℝ} (j : ℤ) (low : j ≤ a) (le : a ≤ b) (high : b ≤ j + 1) :
      Close (b - a) (roundRandomly a) (roundRandomly b) := by
    rw [roundRandomly_eq low (le.trans high), roundRandomly_eq (low.trans le) high]
    exact ((close_coin _ _).map _).mono (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
  have low := Int.floor_le y
  have high := Int.lt_floor_add_one y
  obtain same | next := le_total y' (⌊y⌋ + 1)
  · exact cell _ low le same
  obtain far | near := le_total 1 (y' - y)
  · exact (close_one _ _).mono far
  -- Otherwise we pass through the one integer between them.
  have second := cell (⌊y⌋ + 1) (by simp) next (by push_cast; linarith)
  exact ((cell _ low high.le le_rfl).trans second).mono (by linarith)

theorem abs_sub_le_of_mem_roundRandomly {y : ℝ} {z : ℤ} (h : z ∈ (roundRandomly y).support) : |z - y| ≤ 1 := by
  obtain ⟨up, -, rfl⟩ := Law.mem_support_map.1 h
  have low := Int.floor_le y
  have high := Int.lt_floor_add_one y
  split_ifs <;> push_cast <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Arrays of numbers in fixed point -/

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J] {S : ℕ}

/-- An array of numbers between `-2 ^ S` and `2 ^ S`, each with `S` binary digits after the point. -/
abbrev Digits (S : ℕ) (I : Type) : Type := I × Fin (2 * S + 1) → Bool

/-- The numbers that the digits stand for. The digits of `y` are those of `y + 2 ^ S`, so there is no sign. -/
def entries (w : Digits S I) (i : I) : ℝ := (∑ j, if w (i, j) then 2 ^ j.val else 0) / 2 ^ S - 2 ^ S

/-- The digits of one number, after rounding it at random. -/
def roundEntry (S : ℕ) (y : ℝ) : Law (Fin (2 * S + 1) → Bool) :=
  (roundRandomly (2 ^ S * (y + 2 ^ S))).map fun z j => z / 2 ^ j.val % 2 = 1

/-- An array, rounded at random to `S` places. -/
def rounded (S : ℕ) (y : I → ℝ) : Law (Digits S I) := (Law.pi fun i => roundEntry S (y i)).map fun w q => w q.1 q.2

/-- The same for a matrix. -/
def roundedMatrix (S : ℕ) (A : Matrix I J ℝ) : Law (Digits S (I × J)) := rounded S fun q => A q.1 q.2

theorem close_roundEntry (S : ℕ) (y y' : ℝ) : Close (2 ^ S * |y - y'|) (roundEntry S y) (roundEntry S y') :=
  ((close_roundRandomly _ _).map _).mono (by simp [← mul_sub, abs_mul])

/-- Arrays that are much closer than the mesh have nearly the same rounding. -/
theorem close_rounded {y y' : I → ℝ} {ε : ℝ} (near : ∀ i, |y' i - y i| ≤ ε) :
    Close (Fintype.card I * (2 ^ S * ε)) (rounded S y) (rounded S y') := by
  have each (i : I) : Close (2 ^ S * ε) (roundEntry S (y i)) (roundEntry S (y' i)) :=
    ((close_roundEntry S _ _).mono (by grw [near i])).symm
  exact ((Close.pi each).map _).mono (by simp)

/-- An integer that fits in `b` binary digits is the sum of their values. -/
private theorem sum_digits {z : ℤ} {b : ℕ} (nonneg : (0 : ℝ) ≤ z) (fits : (z : ℝ) < 2 ^ b) :
    ∑ j : Fin b, (if z / 2 ^ j.val % 2 = 1 then (2 : ℝ) ^ j.val else 0) = z := by
  lift z to ℕ using mod_cast nonneg
  have expansion : ∑ j : Fin b, z / 2 ^ j.val % 2 * 2 ^ j.val = z :=
    congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply ⟨z, mod_cast fits⟩)
  norm_cast
  refine (sum_congr rfl fun j _ => ?_).trans expansion
  obtain digit | digit := (z / 2 ^ j.val).mod_two_eq_zero_or_one <;> simp [digit]

/-- A number that is in range is rounded by at most the mesh. -/
theorem abs_entries_sub_le {y : I → ℝ} {w : Digits S I} (mem : w ∈ (rounded S y).support) {i : I}
    (range : |y i| + 1 < 2 ^ S) : |entries w i - y i| ≤ 1 / 2 ^ S := by
  obtain ⟨w, each, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨z, drawn, digits⟩ := Law.mem_support_map.1 (Law.mem_support_pi.1 each i)
  have large : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ one_le_two
  have pos : (0 : ℝ) < 2 ^ S := by positivity
  -- The integer `z` is within 1 of `2 ^ S (y i + 2 ^ S)`, so none of its digits is lost.
  obtain ⟨low, high⟩ := abs_le.1 (abs_sub_le_of_mem_roundRandomly drawn)
  obtain ⟨above, below⟩ := abs_lt.1 (lt_sub_iff_add_lt.2 range)
  have nonneg : (0 : ℝ) ≤ z := by linarith [mul_lt_mul_of_pos_left above pos]
  have fits : (z : ℝ) < 2 ^ (2 * S + 1) := by
    rw [show (2 : ℝ) ^ (2 * S + 1) = 2 * (2 ^ S * 2 ^ S) by ring]
    linarith [mul_lt_mul_of_pos_left below pos]
  have value : ∑ j : Fin (2 * S + 1), (if w i j then (2 : ℝ) ^ j.val else 0) = z := by
    simpa only [← digits, decide_eq_true_eq] using sum_digits nonneg fits
  rw [entries, value, sub_sub, div_sub' pos.ne', abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) pos.le

@[fun_prop] theorem measurable_roundEntry (S : ℕ) : Measurable (roundEntry S) := by
  suffices Measurable roundRandomly by unfold roundEntry; fun_prop
  refine measurable_law_iff.2 fun φ => ?_
  simp only [roundRandomly, Law.ex_map, ex_coin (Int.fract_nonneg _) (Int.fract_lt_one _).le]
  fun_prop

@[fun_prop] theorem measurable_rounded {y : Ω → I → ℝ} (hy : Measurable y) : Measurable fun ω => rounded S (y ω) := by
  unfold rounded; fun_prop

@[fun_prop] theorem measurable_roundedMatrix {A : Ω → Matrix I J ℝ} (hA : Measurable A) :
    Measurable fun ω => roundedMatrix S (A ω) :=
  measurable_rounded (Measurable.of_eval fun _ => hA.eval.eval)

/-! ## A machine can round a computable number -/

/-- It rounds a close rational number instead, which gives nearly the same law. -/
@[ptime] theorem papprox_roundEntry {α : Type} {e : α → Tree} {S : α → ℕ} {y : α → ℝ} (hS : PTime e S)
    (hy : RealTime e y) : PApprox e fun a => roundEntry (S a) (y a) := by
  have scaled : RealTime e fun a => 2 ^ S a * (y a + 2 ^ S a) := by polytime
  obtain ⟨q, hq, near⟩ := scaled.exists_digits
  refine papprox_of_limit (ν := fun a k => (roundRandomly (q a k)).map fun z j => z / 2 ^ j.val % 2 = 1) ?_
    fun a k => ((close_roundRandomly _ _).map _).mono (near a k)
  simp only [roundRandomly, Int.fract, Rat.floor_cast, Law.map_map]
  polytime

end PlantedClique.Pca
