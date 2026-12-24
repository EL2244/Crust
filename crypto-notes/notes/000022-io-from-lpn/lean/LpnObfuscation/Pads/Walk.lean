import Shared.Probability.Basic
import Shared.Cryptography.Definitions.Attackers
import Shared.Complexity.Math.F2

/-! # The walk of one coin (Section 5)

A coin lands on 1 with probability `p`. A step moves `p` up or down by a fraction `b` of its distance to the nearer end
of [0, 1]. The mean of `p` is constant, and yet the distance decays exponentially. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Set

variable {b p μ : ℝ}

/-- The distance from `p` to the nearer end of [0, 1]. -/
def gap (p : ℝ) : ℝ := min p (1 - p)

/-- One step, in the direction given by the bit `v`. -/
def step (b p : ℝ) (v : F2) : ℝ := if v = 0 then p + b * gap p else p - b * gap p

/-- The position after `h` steps in the directions `v`. -/
def walk (b : ℝ) : {h : ℕ} → ℝ → Str h → ℝ
  | 0, p, _ => p
  | _ + 1, p, v => walk b (step b p (v 0)) (Fin.tail v)

theorem gap_nonneg (hp : p ∈ Icc 0 1) : 0 ≤ gap p := le_min hp.1 (sub_nonneg.2 hp.2)

theorem step_mem (hb : b ∈ Icc 0 1) (hp : p ∈ Icc 0 1) (v : F2) : step b p v ∈ Icc 0 1 := by
  have : b * gap p ≤ gap p := mul_le_of_le_one_left (gap_nonneg hp) hb.2
  have : 0 ≤ b * gap p := mul_nonneg hb.1 (gap_nonneg hp)
  have : gap p ≤ p := min_le_left ..
  have : gap p ≤ 1 - p := min_le_right ..
  unfold step
  split_ifs <;> constructor <;> linarith

theorem walk_mem (hb : b ∈ Icc 0 1) {h : ℕ} (hp : p ∈ Icc 0 1) (v : Str h) : walk b p v ∈ Icc 0 1 := by
  induction h generalizing p with
  | zero => exact hp
  | succ h ih => exact ih (step_mem hb hp _) _

/-! ## Tossing the coin in two stages -/

/-- A full step in a noisy direction, followed by the toss, is a shorter step in the true direction, followed by the toss.
The noise has become part of the toss. -/
theorem noisy_step (hμ : μ ∈ Icc 0 (1 / 2)) (hp : p ∈ Icc 0 1) (v : F2) :
    (((bernoulliBit μ).map (v + ·)).bind fun w => bernoulliBit (step 1 p w)) = bernoulliBit (step (1 - 2 * μ) p v) := by
  have full (w) := step_mem (b := 1) (by simp) hp w
  have short := step_mem (b := 1 - 2 * μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ hp v
  refine Law.ext' fun φ => ?_
  simp only [Law.ex_bind, Law.ex_map, ex_bernoulliBit (full _).1 (full _).2, ex_bernoulliBit short.1 short.2,
    ex_bernoulliBit hμ.1 (by linarith [hμ.2])]
  rcases F2.eq_zero_or_one v with rfl | rfl <;> simp [step, (by decide : (1 + 1 : F2) = 0)] <;> ring

/-- A full step in a fair direction does not change the toss. -/
theorem fair_step (hp : p ∈ Icc 0 1) : ((unif F2).bind fun w => bernoulliBit (step 1 p w)) = bernoulliBit p := by
  have := noisy_step (μ := 1 / 2) (by simp) hp 0
  simp only [zero_add, Law.map_id, bernoulliBit_half] at this
  rw [this]
  simp [step]

/-- The nearer end of [0, 1], as a bit. -/
def rounded (p : ℝ) : F2 := if 1 / 2 ≤ p then 1 else 0

theorem pr_ne_rounded (hp : p ∈ Icc 0 1) : (bernoulliBit p).pr (· ≠ rounded p) = gap p := by
  rw [Law.pr_eq, ex_bernoulliBit hp.1 hp.2, gap, rounded]
  by_cases h : 1 / 2 ≤ p
  · rw [ite_eq_left h, min_eq_right (by linarith)]; simp
  · rw [ite_eq_right h, min_eq_left (by linarith)]; simp

/-! ## The distance decays -/

theorem sqrt_add_sqrt_le (hb : b ∈ Icc 0 1) : √(1 + b) + √(1 - b) ≤ 2 * (1 - b ^ 2 / 8) := by
  have up := Real.sq_sqrt (show 0 ≤ 1 + b by linarith [hb.1])
  have down := Real.sq_sqrt (show 0 ≤ 1 - b by linarith [hb.2])
  have small : b ^ 2 ≤ 1 := pow_le_one₀ hb.1 hb.2
  have product : √(1 + b) * √(1 - b) ≤ 1 - b ^ 2 / 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by rw [mul_pow, up, down]; nlinarith [sq_nonneg (b ^ 2)])
  exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by nlinarith [sq_nonneg (b ^ 2)])

/-- A step multiplies the distance by at most `1 + b` in one direction and by `1 - b` in the other. So its square root
shrinks on average. -/
theorem sqrt_gap_step (hb : b ∈ Icc 0 1) (hp : p ∈ Icc 0 1) :
    ((unif F2).ex fun v => √(gap (step b p v))) ≤ (1 - b ^ 2 / 8) * √(gap p) := by
  have root {q c : ℝ} (h : gap q ≤ gap p * c) : √(gap q) ≤ √(gap p) * √c :=
    (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul (gap_nonneg hp) c)
  have both : √(gap (p + b * gap p)) + √(gap (p - b * gap p)) ≤ √(gap p) * √(1 + b) + √(gap p) * √(1 - b) := by
    rcases min_choice p (1 - p) with (near : gap p = _) | (near : gap p = _)
    · exact add_le_add (root ((min_le_left ..).trans_eq (by rw [near]; ring)))
        (root ((min_le_left ..).trans_eq (by rw [near]; ring)))
    · exact (add_comm ..).trans_le <| add_le_add (root ((min_le_right ..).trans_eq (by rw [near]; ring)))
        (root ((min_le_right ..).trans_eq (by rw [near]; ring)))
  rw [ex_unif_F2, step, step, ite_eq_left rfl, ite_eq_right one_ne_zero]
  linarith [mul_le_mul_of_nonneg_left (sqrt_add_sqrt_le hb) (Real.sqrt_nonneg (gap p))]

theorem sqrt_gap_walk (hb : b ∈ Icc 0 1) (hp : p ∈ Icc 0 1) (h : ℕ) :
    ((unif (Str h)).ex fun v => √(gap (walk b p v))) ≤ (1 - b ^ 2 / 8) ^ h * √(gap p) := by
  have factor : 0 ≤ 1 - b ^ 2 / 8 := by linarith [pow_le_one₀ (n := 2) hb.1 hb.2]
  induction h generalizing p with
  | zero => simp [walk]
  | succ h ih =>
    calc _ = (unif F2).ex fun v₀ => (unif (Str h)).ex fun v => √(gap (walk b (step b p v₀) v)) := by
          rw [← law_id, law_finCons]; rfl
      _ ≤ (unif F2).ex fun v₀ => (1 - b ^ 2 / 8) ^ h * √(gap (step b p v₀)) :=
          Law.ex_mono _ fun v₀ => ih (step_mem hb hp v₀)
      _ ≤ _ := by
          rw [Law.ex_const_mul, pow_succ _ h, mul_assoc]
          exact mul_le_mul_of_nonneg_left (sqrt_gap_step hb hp) (pow_nonneg factor h)

/-- **After `h` steps the coin is exponentially close to being decided.** -/
theorem gap_walk (hb : b ∈ Icc 0 1) (hp : p ∈ Icc 0 1) (h : ℕ) :
    ((unif (Str h)).ex fun v => gap (walk b p v)) ≤ (1 - b ^ 2 / 8) ^ h := by
  have factor : 0 ≤ 1 - b ^ 2 / 8 := by linarith [pow_le_one₀ (n := 2) hb.1 hb.2]
  have le_one {q : ℝ} (hq : q ∈ Icc 0 1) : gap q ≤ 1 := min_le_of_left_le hq.2
  calc _ ≤ (unif (Str h)).ex fun v => √(gap (walk b p v)) :=
        Law.ex_mono _ fun v => Real.le_sqrt_self_iff.2 (le_one (walk_mem hb hp v))
    _ ≤ (1 - b ^ 2 / 8) ^ h * √(gap p) := sqrt_gap_walk hb hp h
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg factor h) (Real.sqrt_le_one.2 (le_one hp))

end LpnObfuscation
