import RamSpace.Background.Numbering
import RamSpace.Definitions
import Shared.LinearAlgebra.Exponents
import Shared.LinearAlgebra.Logb

/-!
# Estimates for `t^(2/3) · w · log(tw)`

The algorithm is analysed in whole numbers, for a cube of `a³` steps. This file compares that count with `spaceBound`, and has the
other facts about real powers and logarithms that the theorems need.
-/

namespace RamSpace

open Filter Real Shared

variable {t t' w w' : ℕ}

/-! ## Logarithms -/

private theorem one_le_logb_mul (h : 2 ≤ t * w) : 1 ≤ logb 2 (t * w) := one_le_logb one_lt_two (by exact_mod_cast h)

private theorem natSize_le_logb (h : 2 ≤ t * w) : (Nat.size (t * w) : ℝ) ≤ 2 * logb 2 (t * w) := by
  have floor := log2_le_logb (t * w)
  have length : (Nat.size (t * w) : ℝ) ≤ (t * w).log2 + 1 := by
    exact_mod_cast Nat.le_add_of_sub_le (log2_eq_natSize_sub_one _).ge
  push_cast at floor
  linarith [one_le_logb_mul h]

private theorem logb_mul_le (m n : ℕ) : logb 2 (m * n) ≤ logb 2 m + n := by
  rcases eq_or_ne (m * n : ℝ) 0 with zero | nonzero
  · rw [zero, logb_zero]
    positivity
  · rw [logb_mul (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero)]
    exact add_le_add le_rfl (logb_two_le_self n.cast_nonneg)

/-! ## The cube -/

/-- The side of the least cube that holds `t` steps. -/
noncomputable def cubeRoot (t : ℕ) : ℕ := ⌈(t : ℝ) ^ (1 / 3 : ℝ)⌉₊

theorem cubeRoot_le {t a : ℕ} : cubeRoot t ≤ a ↔ t ≤ a ^ 3 := by
  rw [cubeRoot, Nat.ceil_le, one_div, rpow_inv_le_iff_of_pos t.cast_nonneg a.cast_nonneg three_pos]
  norm_cast

/-- A face of the cube: `a²` words, with a scalar of about `log(aw)` bits for each of their bits. -/
def cubeSpace (a w : ℕ) : ℕ := a * a * w * Nat.size (a * w)

theorem le_cubeSpace {a : ℕ} (ha : 0 < a) (hw : 0 < w) : a ≤ cubeSpace a w ∧ w ≤ cubeSpace a w := by
  have log : 0 < Nat.size (a * w) := Nat.size_pos.2 (Nat.mul_pos ha hw)
  have pos : 0 < cubeSpace a w := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha ha) hw) log
  exact ⟨Nat.le_of_dvd pos (((Nat.dvd_mul_left a a).mul_right _).mul_right _),
    Nat.le_of_dvd pos ((Nat.dvd_mul_left w _).mul_right _)⟩

theorem cubeRoot_le_rpow (ht : 1 ≤ t) : (cubeRoot t : ℝ) ≤ 2 * (t : ℝ) ^ (1 / 3 : ℝ) :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (one_le_rpow (Nat.one_le_cast.2 ht) (by norm_num)))

theorem cubeSpace_le (ht : 1 ≤ t) (hw : 2 ≤ w) : cubeSpace (cubeRoot t) w ≤ 8 * spaceBound t w := by
  have face : (cubeRoot t : ℝ) * cubeRoot t ≤ 4 * (t : ℝ) ^ (2 / 3 : ℝ) := by
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) (cubeRoot_le_rpow ht)).trans_eq ?_
    rw [mul_mul_mul_comm, ← rpow_add (by exact_mod_cast ht)]
    norm_num
  have side : cubeRoot t ≤ t := cubeRoot_le.2 (Nat.le_self_pow (by decide) t)
  have scalar : (Nat.size (cubeRoot t * w) : ℝ) ≤ 2 * logb 2 (t * w) :=
    (Nat.cast_le.2 (Nat.size_le_size (Nat.mul_le_mul_right w side))).trans (natSize_le_logb (Nat.mul_le_mul ht hw))
  rw [← Nat.cast_le (α := ℝ), cubeSpace]
  push_cast
  calc _ ≤ 4 * (t : ℝ) ^ (2 / 3 : ℝ) * w * (2 * logb 2 (t * w)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right face w.cast_nonneg) scalar (Nat.cast_nonneg _) (by positivity)
    _ = 8 * ((t : ℝ) ^ (2 / 3 : ℝ) * w * logb 2 (t * w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)

/-! ## The bound grows, and has room for a word and a counter -/

theorem spaceBound_le_spaceBound (ht : t ≤ t') (hw : w ≤ w') : spaceBound t w ≤ spaceBound t' w' := by
  simp only [spaceBound, ← Nat.cast_mul]
  exact Nat.ceil_mono (mul_le_mul (by gcongr) (logb_natCast_le_logb_natCast one_le_two (Nat.mul_le_mul ht hw))
    (logb_two_natCast_nonneg _) (by positivity))

private theorem le_spaceBound_of_le {n : ℕ} (ht : 1 ≤ t) (h : (n : ℝ) ≤ w * logb 2 (t * w)) : n ≤ spaceBound t w := by
  refine (Nat.cast_le (α := ℝ)).1 (h.trans (le_trans ?_ (Nat.le_ceil _)))
  rw [mul_assoc]
  exact le_mul_of_one_le_left (n.cast_nonneg.trans h) (one_le_rpow (by exact_mod_cast ht) (by norm_num))

theorem le_spaceBound (ht : 1 ≤ t) (hw : 2 ≤ w) : w ≤ spaceBound t w :=
  le_spaceBound_of_le ht (le_mul_of_one_le_right w.cast_nonneg (one_le_logb_mul (Nat.mul_le_mul ht hw)))

theorem natSize_le_spaceBound (ht : 1 ≤ t) (hw : 2 ≤ w) : Nat.size t ≤ spaceBound t w :=
  have two : 2 ≤ t * w := Nat.mul_le_mul ht hw
  le_spaceBound_of_le ht <| calc
    (Nat.size t : ℝ) ≤ Nat.size (t * w) := Nat.cast_le.2 (Nat.size_le_size (Nat.le_mul_of_pos_right t (by omega)))
    _ ≤ 2 * logb 2 (t * w) := natSize_le_logb two
    _ ≤ w * logb 2 (t * w) := mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (zero_le_one.trans (one_le_logb_mul two))

/-! ## Particular word lengths -/

private theorem ceil_le_mul {x y : ℝ} {k : ℕ} (h : x ≤ k * y) (c : ℕ) : ⌈x⌉₊ ≤ (c + k) * (⌈y⌉₊ + 1) :=
  (Nat.ceil_le.2 (by rw [Nat.cast_mul]; exact h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil y) k.cast_nonneg))).trans
    (Nat.mul_le_mul (Nat.le_add_left k c) (Nat.le_succ ⌈y⌉₊))

private theorem le_add_mul {n c k m : ℕ} (h : n ≤ c) : n ≤ (c + k) * (m + 1) :=
  (h.trans (Nat.le_add_right c k)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)

/-- A constant factor in the word length is a constant factor in the space. -/
theorem spaceBound_const_mul (c : ℕ) : ∃ k, ∀ t w, spaceBound t (c * w) ≤ k * (spaceBound t w + 1) := by
  refine ⟨spaceBound 1 c + c * (c + 1), fun t w => ?_⟩
  obtain zero | one | two : t * w = 0 ∨ t * w = 1 ∨ 2 ≤ t * w := by omega
  · rcases Nat.mul_eq_zero.1 zero with rfl | rfl <;> simp [spaceBound]
  · exact le_add_mul (by rw [Nat.eq_one_of_mul_eq_one_right one, Nat.eq_one_of_mul_eq_one_left one, mul_one])
  have log : logb 2 (t * (c * w)) ≤ (c + 1) * logb 2 (t * w) := by
    have sum := logb_mul_le (t * w) c
    rw [Nat.cast_mul, mul_right_comm, mul_assoc] at sum
    linarith [le_mul_of_one_le_right c.cast_nonneg (one_le_logb_mul two)]
  refine ceil_le_mul ?_ _
  push_cast
  exact (mul_le_mul_of_nonneg_left log (by positivity)).trans_eq (by ring)

/-- A constant factor in the time costs no more than one in the word length. -/
theorem spaceBound_mul_le {c : ℕ} (pos : 1 ≤ c) (t w : ℕ) : spaceBound (c * t) w ≤ spaceBound t (c * w) := by
  have root : (c : ℝ) ^ (2 / 3 : ℝ) ≤ c := rpow_le_self_of_one_le (Nat.one_le_cast.2 pos) (by norm_num)
  rw [spaceBound, spaceBound, ← Nat.cast_mul, ← Nat.cast_mul, mul_assoc c, mul_left_comm c]
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_right ?_ (logb_two_natCast_nonneg _))
  rw [Nat.cast_mul, Nat.cast_mul, mul_rpow c.cast_nonneg t.cast_nonneg, ← mul_assoc, mul_comm _ (c : ℝ)]
  gcongr

/-- For `w = O(log t)` the bound is `O(t^(2/3) · log² t)`. -/
theorem spaceBound_of_log (c : ℕ) : ∃ k, ∀ t w : ℕ, w ≤ c * t.log2 + c →
    spaceBound t w ≤ k * (⌈(t : ℝ) ^ (2 / 3 : ℝ) * logb 2 t ^ 2⌉₊ + 1) := by
  refine ⟨spaceBound 1 c + 2 * c * (2 * c + 1), fun t w hw => ?_⟩
  rcases le_or_gt t 1 with short | long
  · have zero : t.log2 = 0 := by interval_cases t <;> rfl
    exact le_add_mul (spaceBound_le_spaceBound short (by simpa [zero] using hw))
  have one : 1 ≤ logb 2 t := one_le_logb one_lt_two (by exact_mod_cast long)
  have word : (w : ℝ) ≤ c * (2 * logb 2 t) := calc
    (w : ℝ) ≤ c * (t.log2 + 1) := by exact_mod_cast hw
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [log2_le_logb t]) c.cast_nonneg
  have log : logb 2 (t * w) ≤ (2 * c + 1) * logb 2 t := by linarith [logb_mul_le t w]
  refine ceil_le_mul ?_ _
  calc _ ≤ (t : ℝ) ^ (2 / 3 : ℝ) * w * ((2 * c + 1) * logb 2 t) := by gcongr
    _ ≤ (t : ℝ) ^ (2 / 3 : ℝ) * (c * (2 * logb 2 t)) * ((2 * c + 1) * logb 2 t) := by gcongr
    _ = _ := by push_cast; ring

/-- With `L = ⌈log(t + 2)⌉`, fewer than `2 ^ L` steps on words of `O(L)` bits take space `O(t^(2/3) · log² t)`. -/
theorem spaceBound_clog (c c' : ℕ) : ∃ k, ∀ t : ℕ, spaceBound (2 ^ Nat.clog 2 (t + 2) - 1) (c + c' * Nat.clog 2 (t + 2)) ≤
    k * (⌈(t : ℝ) ^ (2 / 3 : ℝ) * logb 2 t ^ 2⌉₊ + 1) := by
  obtain ⟨k, bound⟩ := spaceBound_of_log (4 * c + 8 * c')
  refine ⟨k + spaceBound (2 ^ Nat.clog 2 2 - 1) (c + c' * Nat.clog 2 2), fun t => ?_⟩
  rcases eq_or_ne t 0 with rfl | pos
  · exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have log : Nat.clog 2 (t + 2) ≤ t.log2 + 2 := Nat.clog_le_of_le_pow (by have := t.lt_log2_self; rw [pow_succ]; omega)
  have time := (Nat.pow_le_pow_right two_pos log).trans_eq (pow_add ..)
  have := Nat.log2_self_le pos
  calc _ ≤ spaceBound (4 * t) (c + c' * (t.log2 + 2)) := spaceBound_le_spaceBound (by omega) (by gcongr)
    _ ≤ _ := (spaceBound_mul_le (by decide) ..).trans <|
      (bound t _ (by nlinarith [Nat.zero_le (c * t.log2), Nat.zero_le (c' * t.log2)])).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem le_spaceBound_log (t : ℕ) : ⌈(t : ℝ) ^ (2 / 3 : ℝ) * logb 2 t ^ 2⌉₊ ≤ spaceBound t (Nat.log 2 t + 1) := by
  rw [spaceBound, ← Nat.cast_mul, mul_assoc, sq]
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_mul (by exact_mod_cast (logb_lt_natLog_two_add_one t).le)
    (logb_natCast_le_logb_natCast one_le_two (Nat.le_mul_of_pos_right t (Nat.succ_pos _))) (logb_two_natCast_nonneg _)
    (Nat.cast_nonneg _)

/-- A power of `log t` is `O(t^(2/3) · log² t)`. -/
theorem pow_log_le (c k : ℕ) : ∃ C, ∀ t : ℕ, (c * t.log2 + c) ^ k ≤ C * (⌈(t : ℝ) ^ (2 / 3 : ℝ) * logb 2 t ^ 2⌉₊ + 1) := by
  obtain ⟨C, le⟩ := (((ExponentAtMost.id.log.const_mul c).add_const le_rfl c).pow_small k).exists_le (β := 2 / 3) (by norm_num)
  refine ⟨C + 1, fun t => ?_⟩
  have root : ⌈(t : ℝ) ^ (2 / 3 : ℝ)⌉₊ ≤ ⌈(t : ℝ) ^ (2 / 3 : ℝ) * logb 2 t ^ 2⌉₊ + 1 := by
    rcases le_or_gt t 1 with short | long
    · exact le_add_left (Nat.ceil_le.2 ((rpow_le_one t.cast_nonneg (by exact_mod_cast short) (by norm_num)).trans (by simp)))
    · exact le_add_right (Nat.ceil_mono (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (one_le_logb one_lt_two (by exact_mod_cast long)))))
  have := le t
  rw [Nat.log2_eq_log_two]
  nlinarith [Nat.zero_le (C * ⌈(t : ℝ) ^ (2 / 3 : ℝ) * logb 2 t ^ 2⌉₊)]

/-! ## Exponents -/

theorem exists_exponent {t : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (ht : (fun n => (t n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ (3 / 2 - ε)) : ∃ θ : ℝ, 1 ≤ θ ∧ θ < 3 / 2 ∧ ExponentAtMost t θ := by
  obtain ⟨C, pos, bound⟩ := Asymptotics.isBigO_iff'.1 ht
  refine ⟨max (3 / 2 - ε) 1, le_max_right .., max_lt (by linarith) (by norm_num), .of_le_mul C fun δ hδ => ?_⟩
  filter_upwards [bound, eventually_ge_atTop 1] with n h hn
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [le_max_left (3 / 2 - ε) 1])) pos.le)

theorem exponent_spaceBound {t w : ℕ → ℕ} {θ η : ℝ} (time : ExponentAtMost t θ) (nonneg : 0 ≤ θ) (hw : ExponentAtMost w η) :
    ExponentAtMost (fun n => spaceBound (t n) (w n)) (2 / 3 * θ + η) := by
  have whole (t w : ℕ) : spaceBound t w ≤ ⌈(t : ℝ) ^ (2 / 3 : ℝ)⌉₊ * w * (Nat.log 2 (t * w) + 1) := by
    rw [spaceBound, Nat.ceil_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, ← Nat.cast_mul t]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil _) w.cast_nonneg) (logb_lt_natLog_two_add_one _).le
      (logb_two_natCast_nonneg _) (by positivity)
  exact (((time.ceil_rpow nonneg (by norm_num)).mul hw).mul_small ((time.mul hw).log.add_const le_rfl 1)).of_le
    fun n => whole (t n) (w n)

/-- For `t = O(n^(3/2 - ε))` and `w = n^o(1)` the bound is `n^(1 - 2ε/3 + o(1))`, which is `o(n)`. -/
theorem spaceBound_sublinear {t w : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε) (hw : ExponentAtMost w 0)
    (ht : (fun n => (t n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ (3 / 2 - ε)) (c : ℕ) :
    ∀ᶠ n in atTop, c * spaceBound (t n) (w n) ≤ n := by
  obtain ⟨θ, one, below, time⟩ := exists_exponent hε ht
  filter_upwards [((exponent_spaceBound time (by linarith) hw).const_mul c).eventually_le (β := 1) (by linarith)] with n h
  rwa [rpow_one, Nat.cast_le] at h

end RamSpace
