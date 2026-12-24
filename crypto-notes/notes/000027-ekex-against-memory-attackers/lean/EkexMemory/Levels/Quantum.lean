import EkexMemory.Levels.Batch
import EkexMemory.Levels.Replacement
import EkexMemory.Levels.Table
import EKEX.Sessions.Security

/-! # One batch against a quantum Eve

She has `T / 2¹⁰` queries and up to 2¹³⁸ `T` gates, which covers circuits and both kinds of machine. Up to 2¹²² steps the bounds for eKEX are enough.
For the last six bits we treat each strength of the measurement by itself. -/

noncomputable section
namespace EkexMemory
open EKEX Finset
set_option exponentiation.threshold 3000
set_option synthInstance.maxSize 2000
open Watching Strategy.Circuit
variable {P : Protocol} {R : RunModel P} {G : GateSet} {T : ℝ}

theorem slopes (i₀ : ℕ) {s : ℝ} (large : 1 / 8 ≤ s) : Slopes 0.0004 (s * κmax) 282 i₀ fun n => s * slope i₀ n := by
  have κ0 : (0 : ℝ) < κmax ∧ (κmax : ℝ) ≤ 1 := by norm_num [κmax]
  have above (n : ℕ) : (κmax : ℝ) / 2 ≤ slope i₀ n := by cases n <;> rw [slope] <;> push_cast <;> exact le_max_left _ _
  have square {y : ℝ} {x : ℚ} (nonneg : 0 ≤ y) (le : y ≤ x) : y ≤ ((max (κmax / 2) (root x) : ℚ) : ℝ) ^ 2 :=
    (Real.sqrt_le_iff.1 ((sqrt_le_root nonneg le).trans (Rat.cast_le.2 (le_max_right _ _)))).2
  refine ⟨?_, fun n => by linarith [mul_le_mul_of_nonneg_left (above n) (by linarith : 0 ≤ s)], fun n => ?_⟩
  · have first : 64 / (1 + i₀) ≤ (slope i₀ 0 : ℝ) ^ 2 := square (by positivity) (by push_cast; rfl)
    rw [div_le_iff₀ (by positivity)] at first
    linarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num) large 2) first (by norm_num) (sq_nonneg s)]
  have c0 : (0 : ℝ) ≤ slope i₀ n := by linarith [above n, κ0.1]
  have nonneg : (0 : ℝ) ≤ κmax * slope i₀ n / 2 + 0.0004 * (282 * (282 + i₀) / (2 * 282 + i₀)) * slope i₀ n ^ 2 := by have := κ0.1; positivity
  have next : _ ≤ (slope i₀ (n + 1) : ℝ) ^ 2 := square nonneg (by push_cast; rfl)
  linarith only [mul_le_mul_of_nonneg_left next (sq_nonneg s)]

theorem grover_le {scale : ℝ} (pos : 0 < scale) (le : scale ≤ 1) (i : ℕ) : grover (scale * 2 ^ 118) i ≤ scale * detections i := by
  refine (mul_le_mul_of_nonneg_right (by linarith [level_le_one i] : 1 + level i ≤ 2) (by positivity)).trans ?_
  rw [detections]; push_cast
  simp (disch := positivity) only [mul_min_of_nonneg]
  refine min_le_min ?_ (le_of_eq (by field_simp; ring))
  have := mul_le_mul_of_nonneg_right (pow_le_of_le_one pos.le le three_ne_zero) (by positivity : 0 ≤ ((2 : ℝ) ^ i)⁻¹)
  simp only [div_eq_mul_inv _ ((2 : ℝ) ^ i)]
  linarith only [this]

namespace Of402
variable (N : Of402 R (observers G))
include N

/-- Below 2¹²² steps one tangent serves for all replacements. -/
theorem hardToDetect (low : 2 ^ 32 ≤ T) (high : T ≤ 2 ^ 122) :
    P.HardToDetect (observers G) (1.0001 * 2 ^ 138 * T) (2 ^ 272) (20 * (T / 2 ^ 10) ^ 2) (3 / 2 ^ 276) (T / 2 ^ 168) (2 ^ 24) := by
  intro K A Γ Γ0 few total
  have T0 : 0 ≤ T := by linarith
  have root : √Γ ≤ T / 200 := Real.sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg T]⟩
  have batch := N.batch_le 0.5007 0.6335937 (1.76 / 2 ^ 276) 587118 (by decide +kernel) (p := fun y => (K y).pr (· = true))
    (fun _ => Law.pr_nonneg _ _) Γ0 (e := 0.6 * T / 2 ^ 168) (j := 282) (by positivity) fun π views => by
      have := (N.hides (by linarith) (by linarith)).test_pattern_le (ε := 0.0003) (τ' := 0.0007) (n := 19) (by norm_num) (by unfold leak; linarith)
        (by simp [N.firstDegree]) (by simp [N.balance, N.degree]) A Γ0 total 282 π views (fun _ => True) fun _ _ _ => Iff.rfl
      simp only [ite_true, Law.pr_true, one_mul] at this
      exact this.trans (add_le_add (by norm_num) (by ring_nf; linarith only [root, T0, mul_le_mul_of_nonneg_left high T0]))
  push_cast at batch
  rw [Protocol.onAccepted]
  linarith only [batch, Γ0, T0]

/-- One strength, for a machine of `scale * 2¹²⁸` steps. -/
theorem test_le {scale : ℝ} (low : 1 / 64 ≤ scale) (high : scale ≤ 1) (i : ℕ) {K : P.Messages × P.String → Law Bool}
    (A : (observers G).AmplifiesTest K (1.0001 * 2 ^ 266 * scale) (1.001 * 2 ^ 277) (2 ^ 24))
    (total : ∀ m, ∑ x, (K (m, x)).pr (· = true) ≤ scale * detections i) :
    0.604 * (P.onAccepted fun m x => (K (m, x)).pr (· = true)) ≤ scale * atStrength i / 2 ^ 32 := by
  have pos : 0 < scale := by linarith
  have square := Real.sq_sqrt pos.le
  have tangents := slopes (offset i) (s := √scale) (Real.le_sqrt_of_sq_le (by linarith))
  have one : (1 : ℝ) ≤ offset i := by exact_mod_cast Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have Γ0 : (0 : ℝ) ≤ detections i := by rw [detections]; push_cast; positivity
  have last : (slope (offset i) 19 : ℝ) ^ 2 ≤ lastSlope (offset i) ^ 2 := by
    refine pow_le_pow_left₀ (Rat.cast_nonneg.2 ?_) (Rat.cast_le.2 (slope_le _ (by omega))) 2
    rw [slope]; exact le_max_of_le_left (by norm_num [κmax])
  have steps : (0 : ℝ) ≤ replaced i * (replaced i + offset i) := mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have chance : ((0.5004 : ℚ) : ℝ) = 1 / 2 + 0.0004 := by norm_num
  have batch := N.batch_le 0.5004 0.6333736 guessChance 586974 (by decide +kernel) (p := fun y => (K y).pr (· = true)) (fun _ => Law.pr_nonneg _ _)
    (Γ := scale * detections i * ((replaced i + offset i) / offset i) ^ 2) (j := replaced i)
    (e := scale * lastSlope (offset i) ^ 2 * (replaced i * (replaced i + offset i)))
    (mul_nonneg (mul_nonneg pos.le Γ0) (sq_nonneg _)) (mul_nonneg (mul_nonneg pos.le (sq_nonneg _)) steps) fun π views =>
      (pattern_le (N.hides (by linarith) (by norm_num)) A (by unfold leak; linarith) (mul_pos (Real.sqrt_pos.2 pos) (by norm_num [κmax]))
        (by rw [mul_pow √scale, square, κmax]; push_cast; linarith only [mul_le_mul_of_nonneg_left high pos.le, pos]) (by positivity) total
        (J := replaced i) (n := 19) tangents one (by exact_mod_cast min_le_left _ _) (by simp [N.firstDegree]) (by simp [N.balance, N.degree]) π views).trans
      (add_le_add (by rw [chance]) (by rw [mul_pow, square]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left last pos.le) steps))
  refine batch.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_up _) pos.le) (by positivity)))
  push_cast; ring

/-- **One batch.** -/
theorem quantum {In : Type} [Complexity.Bits In] {n q size : ℕ} {eve : EKEX.Strategy In n} (E : eve.Circuit G q size) (low : 2 ^ 32 ≤ T)
    (high : T ≤ 2 ^ 128) (few : q ≤ T / 2 ^ 10) (small : size ≤ 1.00001 * 2 ^ 138 * T) (C : Setting P In n) :
    (P.onAccepted fun m x => |C.gain eve m x|) ≤ 99 / 100 / 2 ^ 32 * (T / 2 ^ 128) := by
  have hW : P.runs ≤ 696 := by rw [N.runs]; decide
  have T0 : 0 ≤ T := by linarith
  rcases le_total T (2 ^ 122) with below | above
  · refine (quantum_gain_le hW N.short C E (N.hardToDetect low below) few (by linarith) (by positivity) (by positivity) (by push_cast; linarith)
      (by push_cast; linarith)).trans ?_
    linarith [mul_le_mul_of_nonneg_left high T0]
  obtain ⟨scale, rfl⟩ : ∃ scale, T = scale * 2 ^ 128 := ⟨T / 2 ^ 128, by ring⟩
  have each (i : ℕ) (hi : i ≤ 160) (f : Block → Block) (hf : Complexity.IsProj f) :
      0.604 * P.onAccepted (E.detected hW C i f) ≤ scale * atStrength i / 2 ^ 32 := by
    have := N.test_le (scale := scale) (by linarith) (by linarith) i (E.amplifiesTest hW C N.short hi hf (by push_cast; linarith) (by push_cast; linarith))
    simp only [E.pr_detector] at this
    refine this fun m => le_trans ?_ (grover_le (by linarith) (by linarith) i)
    simp only [detected_eq, ← Law.ex_sum]
    exact Law.ex_le_const _ fun H => Law.ex_le_const _ fun y => E.sum_detects_le hW C (by linarith) (by linarith) i H y _
  refine (P.onAccepted_mono (E.abs_gain_le hW C)).trans ((P.onAccepted_ex _ _).trans_le (Law.ex_le_const _ fun k => ?_))
  refine (P.onAccepted_linear _ levelWeight _ (by positivity)).trans ((add_le_add (sum_le_sum
    (g := fun i => scale / (0.604 * 2 ^ 32) * ((0.708 / (2 - 1 / 2 ^ i) * atStrength i : ℚ) : ℝ)) fun i hi => ?_) le_rfl).trans ?_)
  · have hi : i ≤ 160 := Nat.le_of_lt_succ (mem_range.1 hi)
    have := mul_le_mul_of_nonneg_left (add_le_add (each i hi _ .id) (each i hi _ (Block.isProj_withKey k))) (levelWeight_nonneg i)
    rw [P.onAccepted_add, Rat.cast_mul, show ((0.708 / (2 - 1 / 2 ^ i) : ℚ) : ℝ) = 2 * levelWeight i by rw [levelWeight, level]; push_cast; ring]
    linear_combination this / 0.604
  · rw [← mul_sum, ← Rat.cast_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left (Rat.cast_le.2 sum_atStrength) (div_nonneg (by linarith) (by norm_num))) le_rfl).trans ?_
    push_cast; ring_nf; linarith only [few, T0]

end Of402
end EkexMemory
