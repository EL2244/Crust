import DecodingToLWE.BinaryProblems.LPN
import DecodingToLWE.BinaryProblems.Lists
import DecodingToLWE.LongLists.FromExpDecoding.Lengths

/-! # Two tiny problems that are exponentially hard

Under Exp-Decoding a reduction can afford to succeed with a probability as low as 2 ^ (-t / C), for a large constant C. So it
can bet that the `t` errors fall into different ones of only O(t) blocks, and that O(t) given positions have no error. This
gives a binary subset sum with O(t) lists, and LPN with a bias of 2 ^ (-o(t)). Both are 2 ^ Ω(t)-hard. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2

namespace Exponential

/-- A polynomial loss changes only the constant in the exponent. -/
theorem pow_le {t C a c : ℕ} (c0 : 0 < c) (h : a * c ≤ C) : (2 ^ (t / C)) ^ a ≤ 2 ^ (t / c) := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le c0).2
    ((mul_assoc ..).le.trans ((Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self _ _))))

/-- By Bernoulli's inequality, every `h` factors 1 - x lose at most one half. -/
theorem half_pow_le {x : ℝ} {h j t : ℕ} (h0 : 0 < h) (x0 : 0 ≤ x) (small : h * x ≤ 1 / 2) (few : t ≤ h * j) :
    2⁻¹ ^ j ≤ (1 - x) ^ t := by
  have := mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 h0) x0
  have group : 2⁻¹ ≤ (1 + -x) ^ h := le_trans (by linarith) (one_add_mul_le_pow (by linarith) h)
  refine (pow_le_pow_left₀ (by norm_num) group j).trans ?_
  rw [← pow_mul, ← sub_eq_add_neg]
  exact pow_le_pow_of_le_one (by linarith) (by linarith) few

/-- With `2 h` blocks for each of t = h j errors, the errors fall into different blocks with probability at least 2 ^ (-j). -/
theorem le_apart {h j : ℕ} (h0 : 0 < h) (j0 : 0 < j) : 2⁻¹ ^ j ≤ apart (2 * h * (h * j)) (h * j) := by
  have h1 : (1 : ℝ) ≤ h := Nat.one_le_cast.2 h0
  have j1 : (0 : ℝ) < j := Nat.cast_pos.2 j0
  have inv : (h : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have cancel : (h : ℝ) * (h : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  refine (half_pow_le (x := (h : ℝ)⁻¹ / 2) h0 (by positivity) (by linarith) le_rfl).trans ?_
  rw [apart, le_div_iff₀ (by positivity), ← mul_pow]
  refine le_trans ?_ (Nat.cast_le.2 (Nat.pow_sub_le_descFactorial _ _))
  rw [Nat.cast_pow, Nat.cast_sub ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_succ _))]
  refine pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) ?_ _
  push_cast
  linarith [congrArg (· * ((h : ℝ) * j)) cancel]

/-- Finding `t` errors among `N` positions from `r` parity checks is `L`-hard. -/
def DecodingIsHard [Subroutines] (r N t L : ℕ) : Prop := ProgramHard (searchSyndrome (Fin r) (exactWeight 𝔽 (Fin N) t)).adv L

end Exponential

open Exponential
variable [Subroutines]

/-- Exp-Decoding with the exponent 1 / β, against programs, and with the number of errors as its parameter. -/
def ExpDecodingForPrograms (β : ℝ) : Prop :=
  ∃ c, 0 < c ∧ ∀ᶠ t in atTop, DecodingIsHard (halfLength β t) (2 * halfLength β t) t (2 ^ (t / c))

namespace ExpDecodingForPrograms
variable {β : ℝ} (hard : ExpDecodingForPrograms β) (hβ : 1 < β)
include hard hβ

/-- Decoding stays exponentially hard if O(t) columns are deleted, with an exponent that does not depend on how many. -/
theorem shortened : ∃ c, 0 < c ∧ ∀ M, ∀ᶠ t in atTop, ∀ N, N ≤ 2 * halfLength β t → 2 * halfLength β t ≤ N + M * t →
    DecodingIsHard (halfLength β t) N t (2 ^ (t / c)) := by
  obtain ⟨c₀, pos, hard⟩ := hard
  obtain ⟨c, hc⟩ : ∃ c, 6 * c₀ ≤ c := ⟨_, le_rfl⟩
  have c0 : 0 < c := by omega
  refine ⟨c, c0, fun M => ?_⟩
  filter_upwards [hard, halfLength_subexponential β c0, halfLength_superlinear hβ (8 * c * M + M + 1), eventually_ge_atTop c]
    with t hard size long large N le ge
  generalize halfLength β t = n at hard size long le ge ⊢
  rw [add_mul, add_mul] at long
  refine Decoding.shorten (j := t / c) (ProgramHard.mono hard (by positivity) ((pow_succ _ 5).ge.trans (pow_le pos hc)))
    (by omega) (by omega) size le (by omega) ?_
  calc 4 * t * (2 * n - N) ≤ 4 * (2 * c * (t / c)) * (M * t) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 (le_two_mul_mul_div c0 large)) (by omega)
    _ = t / c * (8 * c * M * t) := by generalize t / c = i; ring
    _ ≤ t / c * N := Nat.mul_le_mul_left _ (by omega)

/-- **Binary subset sum with O(t) lists** is 2 ^ Ω(t)-hard. Its lists have length `5 y`, and it has at least twice as many rows
as there are columns in a fifth of each list. -/
theorem subsetSum : ∃ h, 0 < h ∧ ∀ᶠ t in atTop, ∀ a, t = h * a → ∃ (y : ℕ) (_ : NeZero (5 * y)),
    2 * (2 * h * t * y) ≤ halfLength β t ∧
    ProgramHard (subsetSumIn (Fin (halfLength β t) → 𝔽) (Fin (2 * h * t)) (ZMod (5 * y))).adv (2 ^ a) := by
  obtain ⟨c, c0, shortened⟩ := hard.shortened hβ
  obtain ⟨h, hh⟩ : ∃ h, 2000 * c ≤ h := ⟨_, le_rfl⟩
  have h0 : 0 < h := by omega
  refine ⟨h, h0, ?_⟩
  filter_upwards [shortened (h * 8), halfLength_subexponential β h0, halfLength_superlinear hβ (h * 8), eventually_ge_atTop 1]
    with t shortened size long t0 a ht
  generalize halfLength β t = n at shortened size long ⊢
  have likely : ((2 ^ a : ℕ) : ℝ)⁻¹ ≤ apart (2 * h * t) t := by
    rw [ht, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow]
    exact le_apart h0 (Nat.pos_of_ne_zero fun zero => by rw [zero] at ht; omega)
  have level := pow_le (t := t) c0 hh
  rw [show t / h = a by rw [ht, Nat.mul_div_cancel_left _ h0]] at size level
  have blocks : 2 * t ≤ 2 * h * t := Nat.mul_le_mul_right t (by omega)
  have deleted : h * 8 * t = 4 * (2 * h * t) := by ring
  generalize 2 * h * t = w at likely blocks deleted ⊢
  -- Delete columns until the rest fill `w` blocks of length `4 y`.
  obtain ⟨y, y0, lo, hi⟩ : ∃ y, 0 < y ∧ 2 * (w * y) ≤ n ∧ n < 2 * (w * y) + 2 * w :=
    ⟨n / (2 * w), Nat.div_pos (by omega) (by omega), by rw [← mul_assoc]; exact Nat.mul_div_le _ _,
      by rw [← mul_assoc]; exact Nat.lt_mul_div_succ n (show 0 < 2 * w by omega)⟩
  have columns : w * (4 * y) = 4 * (w * y) := by ring
  have := Nat.mul_le_mul_right y (show 2 ≤ w by omega)
  have : NeZero (5 * y) := ⟨by omega⟩
  refine ⟨y, this, lo, Decoding.lists (b := 4 * y) (ProgramHard.mono (shortened _ ?_ ?_) (by positivity) level)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ likely⟩ <;> omega

/-- **LPN with the bias 2 ^ (-t / h)** is 2 ^ Ω(t)-hard, with an exponent that does not depend on `h`. -/
theorem lpn : ∃ c, 0 < c ∧ ∀ h, 0 < h → ∀ᶠ t in atTop, ∃ n ≤ halfLength β t, ∀ j, t ≤ h * j →
    ∀ (m : Type) [Fintype m], #m ≤ 2 ^ (t / c) → ProgramHard (LPN m (Fin n) 𝔽 ((1 - 2⁻¹ ^ j) / 2)).adv (2 ^ (t / c)) := by
  obtain ⟨c, c0, shortened⟩ := hard.shortened hβ
  obtain ⟨C, hC⟩ : ∃ C, 4000 * c ≤ C := ⟨_, le_rfl⟩
  have C0 : 0 < C := by omega
  refine ⟨C, C0, fun h h0 => ?_⟩
  filter_upwards [shortened 4, halfLength_subexponential β C0, halfLength_superlinear hβ (12 * h), eventually_ge_atTop 1]
    with t shortened size long t0
  rw [mul_assoc] at long
  have := Nat.le_mul_of_pos_left t h0
  obtain ⟨n, hn⟩ : ∃ n, halfLength β t = n + 1 := ⟨halfLength β t - 1, by omega⟩
  rw [hn] at shortened size long ⊢
  refine ⟨n, n.le_succ, fun j hj m _ hm => ?_⟩
  have search := ProgramHard.mono (shortened (2 * n - 2 * t) (by omega) (by omega)) (by positivity) (pow_le c0 hC)
  -- The bias of the noise is at least (1 - 3 t / n) ^ t.
  have bias : 2⁻¹ ^ j ≤ (1 - 3 * (t : ℝ) / n) ^ t := by
    refine half_pow_le h0 (by positivity) ?_ hj
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) two_pos]
    exact_mod_cast (by rw [mul_left_comm]; omega : h * (3 * t) * 2 ≤ 1 * n)
  have nonneg : (0 : ℝ) ≤ 2⁻¹ ^ j := by positivity
  refine (Decoding.lpn (t := t) ?_ (by omega) ?_ hm ?_ ?_ (by linarith only [nonneg])).2 <;> rw [Fintype.card_fin]
  exacts [search, by omega, by omega, by linarith only [bias]]

end ExpDecodingForPrograms
end DecodingToLWE
