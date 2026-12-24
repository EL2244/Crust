import TwoSource.NorCircuits.Circuit
import Shared.LinearAlgebra.Estimates

/-!
# Fan-ins that keep the votes rare (Section 11.1, and Lemma 11.1(c))

The paper fixes the fan-in `W` and searches for a `p` with `(1 - p) ^ W ≈ p`. We fix `p = 1 / P` and search for `W`, so
that a voter only has to compare two strings.
-/

noncomputable section

namespace TwoSource

variable {P t : ℕ}

/-- The largest `w ≤ P²` with `(1 - 1 / P) ^ w ≥ 1 / a`. -/
def largestFanIn (P a : ℕ) : ℕ := Nat.findGreatest (fun w => P ^ w ≤ a * (P - 1) ^ w) (P ^ 2)

/-- The fan-in `W` of a gate below the outputs. -/
def fanIn (P : ℕ) : ℕ := largestFanIn P P

/-- The fan-in `W₀` of an output. -/
def rootFanIn (P : ℕ) : ℕ := largestFanIn P 2 + 1

theorem fanIn_le (P : ℕ) : fanIn P ≤ P ^ 2 := Nat.findGreatest_le _

/-- The limit `P²` never stops the search. -/
theorem le_largestFanIn_iff {a w : ℕ} (pos : 0 < a) (le : a ≤ P) :
    w ≤ largestFanIn P a ↔ (a : ℝ)⁻¹ ≤ (1 - (P : ℝ)⁻¹) ^ w := by
  have ha : (0 : ℝ) < a := by exact_mod_cast pos
  have haP : (a : ℝ) ≤ P := by exact_mod_cast le
  have hP := ha.trans_le haP
  have p_pos := inv_pos.2 hP
  have p_le : (P : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast pos.trans_le le)
  have real (w : ℕ) : P ^ w ≤ a * (P - 1) ^ w ↔ (a : ℝ)⁻¹ ≤ (1 - (P : ℝ)⁻¹) ^ w := by
    have : 1 - (P : ℝ)⁻¹ = (P - 1 : ℕ) / P := by
      rw [Nat.cast_sub (pos.trans_le le), Nat.cast_one, sub_div, div_self hP.ne', one_div]
    rw [this, div_pow, le_div_iff₀ (by positivity), inv_mul_le_iff₀ ha]
    exact_mod_cast Iff.rfl
  refine ⟨fun h => ?_, fun h => Nat.le_findGreatest ?_ ((real w).2 h)⟩
  · exact ((real _).1 (Nat.findGreatest_spec (P := fun w => P ^ w ≤ a * (P - 1) ^ w) (Nat.zero_le (P ^ 2))
      (by simpa using Nat.succ_le_of_lt pos))).trans (pow_le_pow_of_le_one (by linarith) (by linarith) h)
  · have := (inv_le_inv₀ ha (by positivity)).1 (h.trans (Real.one_sub_pow_le_inv p_pos.le p_le w))
    have : (w : ℝ) ≤ P * P := (div_le_iff₀ hP).1 (by rw [div_eq_mul_inv]; linarith)
    rw [sq]
    exact_mod_cast this

theorem le_fanIn (hP : Large P) : P ≤ fanIn P := by
  have large : (1000000 : ℝ) ≤ P := by exact_mod_cast hP.le
  have small : (P : ℝ)⁻¹ ≤ 1000000⁻¹ := inv_anti₀ (by norm_num) large
  refine (le_largestFanIn_iff hP.pos le_rfl).2
    (le_trans ?_ (Real.exp_neg_two_mul_le_one_sub_pow (by positivity) (by linarith) P))
  rw [mul_inv_cancel_right₀ (by positivity)]
  exact le_trans (small.trans (by norm_num)) (Real.one_sub_div_pow_le_exp_neg (n := 4) (t := 2) (by norm_num))

/-- The fan-ins satisfy the hypothesis of Theorem 8.2, because one more input changes the mean of a NOR only by the
factor `1 - p`. -/
theorem balanced_fanIn (hP : Large P) (pos : 0 < t) (le : 2 * t ≤ P) :
    NorCircuit.Balanced (P : ℝ)⁻¹ t (fanIn P) (rootFanIn P) := by
  have gate (w : ℕ) : w ≤ fanIn P ↔ _ := le_largestFanIn_iff hP.pos le_rfl
  have root (w : ℕ) := le_largestFanIn_iff (P := P) (w := w) two_pos (by omega)
  have p_pos : (0 : ℝ) < (P : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hP.pos)
  have small : (P : ℝ)⁻¹ ≤ 1000000⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hP.le)
  have rare : (P : ℝ)⁻¹ ≤ 2⁻¹ * (1 / t) := by
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) (by exact_mod_cast le)
  generalize (P : ℝ)⁻¹ = p at *
  have gate_ge := (gate _).1 le_rfl
  have gate_lt := not_le.1 (mt (gate (fanIn P + 1)).2 (by omega))
  have root_ge := (root _).1 le_rfl
  have root_lt := not_le.1 (mt (root (rootFanIn P)).2 (Nat.not_succ_le_self _))
  rw [pow_succ] at gate_lt
  rw [Nat.cast_ofNat] at root_ge root_lt
  have gate_le : (1 - p) ^ fanIn P ≤ (1 + 2 * p) * p := by
    have : (1 - p) ^ fanIn P ≤ 2 * p := by nlinarith
    nlinarith
  exact {
    p_pos, gate_ge
    p_le := by linarith
    three_le := le_trans (by have := hP.le; omega) (le_fanIn hP)
    fanIn_le := Nat.succ_le_of_lt (not_le.1 fun h => by
      have := (root _).1 h
      rw [Nat.cast_ofNat] at this
      nlinarith)
    gate_le := gate_le.trans (mul_le_mul_of_nonneg_right (by linarith) p_pos.le)
    output_ge := by rw [rootFanIn, pow_succ]; nlinarith
    output_le := by linarith }

end TwoSource
