import CliqueToHypergraph.Reduction.Sizes
import CliqueToHypergraph.Ladder.Inner
import CliqueToHypergraph.Table.Problem
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Estimates

/-!
# Choosing the parameters

The ladder has `h ≈ 100 lg (1/α)` stages, and `Γ ≈ n ^ (1/20)`. Everything that the proof asks of them comes down to
this: `h` is far less than `1 / √α`, and any fixed power of `α ^ h` is far greater than `1 / n` and than `exp (-1/α)`.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

/-- The number of factors in each entry of the forged table. It is even. -/
abbrev factors (d : ℕ) : ℕ := 2 * (120 * (d + extra d))

/-- The bias of the forged table inside the clique is at least this. -/
def leastBias (d h : ℕ) (α : ℝ) : ℝ := (α ^ (6 * h)) ^ factors d / 2

/-- What the ladder, the forgery and the learning step ask of the parameters. -/
structure Parameters (d : ℕ) (α : ℝ) (h n Γ : ℕ) : Prop extends LadderBounds α h n Γ where
  large : 10000 ≤ n
  /-- The XOR lemma brings the advantage of a predictor up to `1 / Γ`. -/
  xor : n < Γ ^ 20
  /-- The likelihood ratios in the predictor are bounded. -/
  few_rows : α ^ 2 * factors d * h ≤ 1 / 20000
  /-- The bias of the table is concentrated. -/
  steady : 10000 * (factors d / √n + Real.exp (-1 / α)) ≤ leastBias d h α ^ 2
  /-- The top of the ladder marks many vertices of the clique, and few others. -/
  many : 2000 * (1 / α ^ 2) ≤ α ^ (6 * h) * (α * √n)
  quiet : 2000 / 2 ^ h.choose 2 ≤ ((α ^ (6 * h)) ^ 2 * α ^ 4 / 2000) ^ 2
  /-- The solver's sets are rich enough. -/
  rich : 1 / α ^ 2 ≤ √(√n)

/-- The orders of magnitude, with a margin `c`. -/
structure Margins (c : ℕ) (α : ℝ) (h n : ℕ) : Prop where
  pos : 0 < α
  stages : 1 ≤ h
  wide : 10000 ≤ c
  few : c * h * √α ≤ 1
  tall : 1 ≤ α ^ 100 * 2 ^ (h - 1)
  short : α ^ 102 * 2 ^ h ≤ 1
  clipping : Real.exp (-1 / α) ≤ (α ^ h) ^ c
  large : 1 ≤ (α ^ h) ^ c * √(√n)

theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : √(√x) ^ 4 = x := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

/-- Every margin can be had for a large enough `K`. -/
theorem exists_margins {c : ℕ} (wide : 10000 ≤ c) {K n : ℕ} (hK : (408 * c) ^ 4 ≤ K) {α : ℝ} (pos : 0 < α)
    (small : K * α ≤ 1) (large : 1 ≤ fading K α * n) : ∃ h, Margins c α h n ∧ fading K α ≤ (α ^ h) ^ c := by
  have hc : (10000 : ℝ) ≤ c := by exact_mod_cast wide
  have hK₁ : (408 * c : ℝ) ≤ K := by exact_mod_cast (Nat.le_self_pow four_ne_zero _).trans hK
  have hK₄ : (408 * c : ℝ) ^ 4 ≤ K := by exact_mod_cast hK
  have hx : (K : ℝ) ≤ 1 / α := (le_div_iff₀ pos).2 small
  have xpos := one_div_pos.2 pos
  have root : 408 * c ≤ √(√(1 / α)) :=
    le_of_pow_le_pow_left₀ four_ne_zero (Real.sqrt_nonneg _) (by rw [sqrt_sqrt_pow_four xpos.le]; linarith)
  have slow : 102 * c * lg (1 / α) ≤ √(1 / α) := by
    have : lg (1 / α) ≤ 4 * √(√(1 / α)) := by
      conv_lhs => rw [← sqrt_sqrt_pow_four xpos.le, Real.logb_pow]
      exact mul_le_mul_of_nonneg_left (Real.logb_two_le_self (by linarith)) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left this c.cast_nonneg, mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg √(1 / α)),
      Real.mul_self_sqrt (Real.sqrt_nonneg (1 / α))]
  have one : 1 ≤ lg (1 / α) := (Real.le_logb_iff_rpow_le (by norm_num) xpos).2 (by rw [Real.rpow_one]; linarith)
  have power (k : ℕ) : α ^ k = (2 : ℝ) ^ (-(k * lg (1 / α))) := by
    rw [← Real.logb_pow, Real.rpow_neg zero_le_two, Real.two_rpow_logb (by positivity), one_div, inv_pow, inv_inv]
  unfold fading at large ⊢
  generalize lg (1 / α) = ℓ at *
  obtain ⟨h, low, high⟩ : ∃ h : ℕ, 100 * ℓ ≤ h ∧ h + 1 ≤ 102 * ℓ :=
    ⟨⌈100 * ℓ⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ 100 * ℓ by linarith)]⟩
  have exponent : (h + 1) * c * ℓ ≤ 102 * c * ℓ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right high (show 0 ≤ c * ℓ by positivity)]
  have nonneg : 0 ≤ (h + 1) * c * ℓ := by positivity
  have hKℓ := mul_le_mul_of_nonneg_right hK₁ (sq_nonneg ℓ)
  have mono {x y : ℝ} (le : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y := Real.rpow_le_rpow_of_exponent_le one_le_two le
  refine ⟨h + 1, ⟨pos, by omega, wide, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · calc _ ≤ √(1 / α) * √α := mul_le_mul_of_nonneg_right
            (by push_cast; linarith [mul_le_mul_of_nonneg_left high c.cast_nonneg]) (Real.sqrt_nonneg _)
      _ = 1 := by rw [← Real.sqrt_mul xpos.le, one_div_mul_cancel pos.ne', Real.sqrt_one]
  · rw [power, Nat.add_sub_cancel, ← Real.rpow_natCast 2, ← Real.rpow_add two_pos]
    exact (Real.rpow_zero 2).ge.trans (mono (by push_cast; linarith))
  · rw [power, ← Real.rpow_natCast 2, ← Real.rpow_add two_pos]
    exact (mono (by push_cast; linarith)).trans (Real.rpow_zero 2).le
  · have : 102 * c * ℓ * ℓ ≤ 1 / α := (Real.mul_self_sqrt xpos.le).le.trans' <|
      mul_le_mul slow ((le_mul_of_one_le_left (by linarith) (by linarith)).trans slow) (by linarith)
        (Real.sqrt_nonneg _)
    have log := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos two_pos) nonneg
    rw [← pow_mul, power, Real.rpow_def_of_pos two_pos, Real.exp_le_exp, neg_div]
    push_cast
    linarith
  · refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
    rw [one_pow, mul_pow, sqrt_sqrt_pow_four n.cast_nonneg, ← pow_mul, ← pow_mul, power]
    exact large.trans (mul_le_mul_of_nonneg_right (mono (by push_cast; linarith)) n.cast_nonneg)
  · rw [← pow_mul, power]
    exact mono (by push_cast; linarith)

namespace Margins

variable {c h n : ℕ} {α : ℝ} (M : Margins c α h n)
include M

theorem mul_sqrt_le (j : ℕ) (hj : j ≤ c * h) : j * √α ≤ 1 :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Real.sqrt_nonneg _)).trans M.few

theorem le_mul_stages {j : ℕ} (hj : j ≤ c) : j ≤ c * h := hj.trans (Nat.le_mul_of_pos_right _ M.stages)

theorem sqrt_le_one : √α ≤ 1 := by simpa using M.mul_sqrt_le 1 (M.le_mul_stages (by have := M.wide; omega))

theorem mul_le (j : ℕ) (hj : j ≤ c * h) : j * α ≤ 1 := by
  rw [← Real.mul_self_sqrt M.pos.le, ← mul_assoc]
  exact mul_le_one₀ (M.mul_sqrt_le j hj) (Real.sqrt_nonneg _) M.sqrt_le_one

theorem le_one : α ≤ 1 := Real.sqrt_le_one.1 M.sqrt_le_one

theorem pow_le : α ^ h ≤ α := pow_le_of_le_one M.pos.le M.le_one (by have := M.stages; omega)

/-- One spare factor `α ^ h` pays for a constant. -/
theorem mul_pow_le (j i : ℕ) (hj : j ≤ c * h) (hi : i < c) : j * (α ^ h) ^ c ≤ (α ^ h) ^ i := by
  have pos := pow_pos M.pos h
  calc j * (α ^ h) ^ c ≤ j * (α ^ h) ^ (i + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le (M.pow_le.trans M.le_one) hi) j.cast_nonneg
    _ = j * α ^ h * (α ^ h) ^ i := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
        ((mul_le_mul_of_nonneg_left M.pow_le j.cast_nonneg).trans (M.mul_le j hj))

theorem le_root (j i : ℕ) (hj : j ≤ c) (hi : i < c) : j ≤ (α ^ h) ^ i * √(√n) :=
  (le_mul_of_one_le_right j.cast_nonneg M.large).trans <| (mul_assoc _ _ _).ge.trans <|
    mul_le_mul_of_nonneg_right (M.mul_pow_le j i (M.le_mul_stages hj) hi) (Real.sqrt_nonneg _)

theorem le_root' (j i : ℕ) (hj : j ≤ c) (hi : i < c) : j ≤ α ^ i * √(√n) :=
  (M.le_root j i hj hi).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos M.pos h).le M.pow_le i) (Real.sqrt_nonneg _))

theorem one_le_root : 1 ≤ √(√n) := by have := M.wide; simpa using M.le_root 1 0 (by omega) (by omega)

theorem root_le : √(√n) ≤ √n := Real.sqrt_le_self_iff.2 (.inr (Real.one_le_sqrt.1 M.one_le_root))

theorem sqrt_le : √n ≤ n := Real.sqrt_le_self_iff.2 (.inr (Real.one_le_sqrt.1 (M.one_le_root.trans M.root_le)))

theorem le_n : c ≤ n := by
  have := M.le_root c 0 le_rfl (by have := M.wide; omega)
  rw [pow_zero, one_mul] at this
  exact_mod_cast this.trans (M.root_le.trans M.sqrt_le)

theorem exists_Γ : ∃ Γ : ℕ, √(√n) < (Γ : ℝ) ^ 5 ∧ (Γ : ℝ) ^ 5 ≤ 32 * √(√n) := by
  obtain ⟨x, one, e⟩ : ∃ x : ℝ, 1 ≤ x ∧ x ^ 5 = √(√n) :=
    ⟨_, Real.one_le_rpow M.one_le_root (by positivity), Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) (by norm_num)⟩
  refine ⟨⌊x⌋₊ + 1, ?_⟩
  rw [← e, Nat.cast_succ, show 32 * x ^ 5 = (x + x) ^ 5 by ring]
  exact ⟨pow_lt_pow_left₀ (Nat.lt_floor_add_one x) (by linarith) (by norm_num),
    pow_le_pow_left₀ (by positivity) (add_le_add (Nat.floor_le (by linarith)) one) 5⟩

theorem ladderBounds {Γ : ℕ} (low : √(√n) < (Γ : ℝ) ^ 5) (high : (Γ : ℝ) ^ 5 ≤ 32 * √(√n)) : LadderBounds α h n Γ := by
  have wide := M.wide
  have pos := M.pos
  refine ⟨pos, ?_, M.stages, ?_, ?_, ?_⟩
  · have := M.mul_le 100 (M.le_mul_stages (by omega)); push_cast at this; linarith
  · exact M.clipping.trans
      (by simpa [← pow_mul, mul_comm] using M.mul_pow_le 1 6 (M.le_mul_stages (by omega)) (by omega))
  · have h₁ := pow_le_one₀ (n := 5) (by positivity) (M.mul_le (6000 * h) (Nat.mul_le_mul_right _ (by omega)))
    have h₂ := M.le_root' 1 5 (by omega) (by omega)
    rw [mul_pow, mul_comm] at h₁
    rw [Nat.cast_one] at h₂
    exact Nat.cast_le.1 <| le_of_pow_le_pow_left₀ (by norm_num) Γ.cast_nonneg <|
      (le_of_mul_le_mul_left (h₁.trans h₂) (by positivity)).trans low.le
  · have twists : (α ^ h) ^ 102 * 2 ^ h ^ 2 ≤ 1 := by
      rw [pow_right_comm, pow_two, pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) M.short
    have : 32 ≤ (α ^ h) ^ 102 * √(√n) := M.le_root 32 102 (by omega) (by omega)
    calc _ ≤ 2 ^ h ^ 2 * ((α ^ h) ^ 102 * √(√n) * √(√n)) :=
          mul_le_mul_of_nonneg_left (high.trans (mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _))) (by positivity)
      _ = (α ^ h) ^ 102 * 2 ^ h ^ 2 * √n := by rw [mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _)]; ring
      _ ≤ √n := mul_le_of_le_one_left (Real.sqrt_nonneg _) twists

/-- The noise at the top of the ladder is far below the response. -/
theorem quiet : 2000 / 2 ^ h.choose 2 ≤ ((α ^ (6 * h)) ^ 2 * α ^ 4 / 2000) ^ 2 := by
  have pos := M.pos
  have even : h.choose 2 * 2 = (h - 1) * h := by
    have := Nat.choose_succ_right_eq h 1
    rwa [Nat.choose_one_right, mul_comm h] at this
  have tall : 1 ≤ (α ^ h) ^ 50 * 2 ^ h.choose 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((one_pow 2).trans_le ?_)
    refine (one_le_pow₀ (n := h) M.tall).trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul 2, ← pow_mul 2, even]; ring
  have spare := (mul_le_mul_of_nonneg_left M.pow_le (Nat.cast_nonneg 2000)).trans
    (M.mul_le 2000 (M.le_mul_stages (by have := M.wide; omega)))
  have β0 := pow_pos pos h
  have βα := M.pow_le
  rw [pow_mul']
  generalize α ^ h = β at *
  calc _ ≤ 2000 * β ^ 50 := by rw [div_le_iff₀ (by positivity)]; linarith
    _ ≤ 2000 * β ^ 35 := by linarith [pow_le_pow_of_le_one β0.le (βα.trans M.le_one) (show 35 ≤ 50 by omega)]
    _ = (2000 * β) ^ 3 * ((β ^ 6) ^ 2 * β ^ 4 / 2000) ^ 2 := by ring
    _ ≤ ((β ^ 6) ^ 2 * β ^ 4 / 2000) ^ 2 := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) spare)
    _ ≤ _ := by gcongr

theorem parameters {d : ℕ} (hc : 80000 * factors d ≤ c) : ∃ Γ, Parameters d α h n Γ := by
  obtain ⟨Γ, low, high⟩ := M.exists_Γ
  replace hc (j : ℕ) (hj : j ≤ 80000) : j * factors d ≤ c := (Nat.mul_le_mul_right _ hj).trans hc
  have wide := M.wide
  have pos := M.pos
  refine ⟨Γ, M.ladderBounds low high, wide.trans M.le_n, ?_, ?_, ?_, ?_, M.quiet, ?_⟩
  · have := pow_lt_pow_left₀ low (Real.sqrt_nonneg _) four_ne_zero
    rw [sqrt_sqrt_pow_four n.cast_nonneg, ← pow_mul] at this
    exact_mod_cast this
  · have := mul_le_one₀ (M.mul_le (20000 * factors d * h) (Nat.mul_le_mul_right _ (hc _ (by omega)))) pos.le M.le_one
    generalize factors d = t at *
    push_cast at this
    linarith
  · have t1 : 1 ≤ factors d := by unfold factors extra; omega
    unfold leastBias
    generalize factors d = t at *
    have h₁ : t / √n ≤ t * (α ^ h) ^ c := by
      rw [div_le_iff₀ (by linarith [M.one_le_root, M.root_le]), mul_assoc]
      exact le_mul_of_one_le_right t.cast_nonneg (M.large.trans (mul_le_mul_of_nonneg_left M.root_le (by positivity)))
    have h₂ := M.mul_pow_le (40000 * (t + 1)) (12 * t) (M.le_mul_stages (by linarith only [hc _ le_rfl, t1]))
      (by linarith only [hc _ le_rfl, t1])
    push_cast at h₂
    rw [show ((α ^ (6 * h)) ^ t / 2) ^ 2 = (α ^ h) ^ (12 * t) / 4 by ring]
    linarith [M.clipping]
  · have : 2000 ≤ (α ^ h) ^ 9 * √(√n) := M.le_root 2000 9 (by omega) (by omega)
    have := M.pow_le
    have := M.root_le
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    calc _ ≤ (α ^ h) ^ 6 * (α ^ h) ^ 3 * √(√n) := by rwa [← pow_add]
      _ ≤ (α ^ h) ^ 6 * α ^ 3 * √n := by gcongr _ * ?_ ^ 3 * ?_
      _ = _ := by ring
  · rw [div_le_iff₀' (by positivity)]
    simpa using M.le_root' 1 2 (by omega) (by omega)

end Margins

end CliqueToHypergraph
