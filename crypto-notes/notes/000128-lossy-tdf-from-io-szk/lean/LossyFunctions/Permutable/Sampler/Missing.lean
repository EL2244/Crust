import Mathlib
import Shared.LinearAlgebra.Binomial

/-!
# The chance of missing a set

Of `l + g` points, `d` are chosen at random. The chance that they miss `g` given points is about `exp (-d * g / l)`. It
is a product of `d` fractions, far too many to multiply. But Vandermonde's identity expands its inverse in a series that
converges like that of the exponential, and a few terms of this series suffice.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Finset

/-- Every `r` factors of at most `r / (r + 1)` halve a product. -/
theorem pow_le_inv_two_pow {x : ℝ} {r : ℕ} (pos : 0 < r) (nonneg : 0 ≤ x) (le : x ≤ r / (r + 1)) (p : ℕ) :
    x ^ (r * p) ≤ 1 / 2 ^ p := by
  have pos : (0 : ℝ) < r := Nat.cast_pos.2 pos
  have bernoulli := one_add_mul_le_pow (a := 1 / (r : ℝ)) (le_trans (by norm_num) (one_div_pos.2 pos).le) r
  rw [mul_one_div_cancel pos.ne', one_add_one_eq_two] at bernoulli
  rw [show (r / (r + 1) : ℝ) = 1 / (1 + 1 / r) by field_simp] at le
  rw [pow_mul, ← one_div_pow]
  refine pow_le_pow_left₀ (pow_nonneg nonneg r) ((pow_le_pow_left₀ nonneg le r).trans ?_) p
  rw [one_div_pow]
  exact one_div_le_one_div_of_le two_pos bernoulli

/-- The chance that `d` of `l + g` points miss `g` given ones. -/
def miss (l g d : ℕ) : ℚ := l.choose d / (l + g).choose d

variable {l g d : ℕ}

theorem miss_nonneg : 0 ≤ miss l g d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem miss_le_one : miss l g d ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (Nat.choose_le_add _ _ _)) (Nat.cast_nonneg _)

theorem miss_eq_zero (h : l < d) : miss l g d = 0 := by simp [miss, Nat.choose_eq_zero_of_lt h]

theorem miss_succ : miss l g (d + 1) = miss l g d * ((l - d : ℕ) / (l + g - d : ℕ)) := by
  rw [miss, miss, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.choose_succ_right_eq,
    ← Nat.choose_succ_right_eq, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 d.succ_ne_zero)]

/-! ## Bounds -/

/-- The union bound. -/
theorem le_miss (h : d ≤ g) : 1 - d * (g / (l + 1) : ℚ) ≤ miss l g d := by
  induction d with
  | zero => simp [miss]
  | succ d ih =>
    have room : (l + 1 : ℚ) ≤ (l + g - d : ℕ) := by exact_mod_cast (by omega : l + 1 ≤ l + g - d)
    have bad : ((l + g - d : ℕ) : ℚ) ≤ g + (l - d : ℕ) := by exact_mod_cast (by omega : l + g - d ≤ g + (l - d))
    have hit : 1 - ((l - d : ℕ) / (l + g - d : ℕ) : ℚ) ≤ g / (l + 1) := by
      rw [one_sub_div (lt_of_lt_of_le (by positivity) room).ne']
      exact div_le_div₀ (Nat.cast_nonneg g) (by linarith) (by positivity) room
    have := (mul_le_mul_of_nonneg_left hit (miss_nonneg (l := l) (g := g) (d := d))).trans
      (mul_le_of_le_one_left (by positivity) miss_le_one)
    rw [miss_succ, Nat.cast_succ]
    linarith [ih (by omega)]

/-- Far beyond the square root of `l`, a miss is exponentially rare. -/
theorem miss_le {r p : ℕ} (root : l < r * r) (far : r * p ≤ d) (h : d ≤ g) : miss l g d ≤ 1 / 2 ^ p := by
  rcases p.eq_zero_or_pos with rfl | pos
  · simpa using miss_le_one
  have wide : r * r ≤ r * g := Nat.mul_le_mul_left r ((Nat.le_mul_of_pos_right r pos).trans (far.trans h))
  have pos : 0 < r := Nat.pos_of_mul_pos_left (l.zero_le.trans_lt root)
  have one : (l / (l + g : ℕ) : ℝ) ≤ r / (r + 1) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (by nlinarith)) (by positivity)]
    exact_mod_cast (by linarith : l * (r + 1) ≤ r * (l + g))
  rw [← Rat.cast_le (K := ℝ)]
  calc (miss l g d : ℝ) = l.choose d / (l + g).choose d := by simp [miss]
    _ ≤ (l / (l + g : ℕ)) ^ d := Nat.choose_div_choose_le_pow (l.le_add_right g) d
    _ ≤ (l / (l + g : ℕ)) ^ (r * p) :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by simp) (by positivity)) far
    _ ≤ _ := by simpa using pow_le_inv_two_pow pos (by positivity) one p

/-! ## The series -/

/-- The chance of hitting exactly `j` of the given points, divided by that of hitting none. -/
def odds (l g d j : ℕ) : ℚ := ∏ i ∈ range j, (((g - i) * (d - i) : ℕ) / ((i + 1) * (l - d + i + 1) : ℕ) : ℚ)

/-- The chance of a miss, computed as if there were never `J` hits or more. -/
def approxMiss (J l g d : ℕ) : ℚ := if d ≤ l then (∑ j ∈ range J, odds l g d j)⁻¹ else 0

theorem odds_nonneg (j : ℕ) : 0 ≤ odds l g d j :=
  prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem odds_succ (j : ℕ) :
    odds l g d (j + 1) = odds l g d j * (((g - j) * (d - j) : ℕ) / ((j + 1) * (l - d + j + 1) : ℕ)) :=
  prod_range_succ _ _

theorem choose_mul_odds (h : d ≤ l) {j : ℕ} (le : j ≤ d) :
    l.choose d * odds l g d j = (g.choose j * l.choose (d - j) : ℕ) := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    have fewer := Nat.choose_succ_right_eq l (d - (j + 1))
    rw [show d - (j + 1) + 1 = d - j by omega, show l - (d - (j + 1)) = l - d + j + 1 by omega] at fewer
    rw [odds_succ, ← mul_assoc, ih (by omega), ← mul_div_assoc, div_eq_iff (Nat.cast_ne_zero.2 (by simp)),
      ← Nat.cast_mul, ← Nat.cast_mul, mul_mul_mul_comm, fewer, ← Nat.choose_succ_right_eq, mul_mul_mul_comm]

/-- Vandermonde's identity. -/
theorem inv_sum_odds (h : d ≤ l) {N : ℕ} (all : d < N) : (∑ j ∈ range N, odds l g d j)⁻¹ = miss l g d := by
  have beyond (j : ℕ) (_ : j ∈ range N) (many : j ∉ range (d + 1)) : odds l g d j = 0 :=
    prod_eq_zero (i := d) (by simpa using many) (by simp)
  rw [← sum_subset (range_subset_range.2 all) beyond, miss, add_comm l, Nat.add_choose_eq_sum_range, Nat.cast_sum,
    ← sum_congr rfl fun j hj => choose_mul_odds h (mem_range_succ_iff.1 hj), ← mul_sum,
    div_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.choose_pos h).ne')]

theorem odds_succ_le {M j : ℕ} (hg : g ≤ d + 1) (near : (d + 1) * (d + 1) ≤ M * (l + 1)) (late : 4 * M ≤ j) :
    odds l g d (j + 1) ≤ odds l g d j / 2 := by
  suffices (g - j) * (d - j) * 2 ≤ 1 * ((j + 1) * (l - d + j + 1)) by
    rw [odds_succ, div_eq_mul_one_div (odds l g d j)]
    refine mul_le_mul_of_nonneg_left ?_ (odds_nonneg j)
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (by simp)) two_pos]
    exact_mod_cast this
  rcases le_or_gt d j with done | more
  · simp [Nat.sub_eq_zero_of_le done]
  have sparse : 4 * (d + 1) < l + 1 := Nat.lt_of_mul_lt_mul_left (a := M) <| by
    linarith [Nat.mul_lt_mul_of_pos_right (show 4 * M < d + 1 by omega) (show 0 < d + 1 by omega)]
  have top := Nat.mul_le_mul (show g - j ≤ d + 1 by omega) (show d - j ≤ d + 1 by omega)
  have bottom := Nat.mul_le_mul (show 4 * M ≤ j + 1 by omega) (show l + 1 ≤ 2 * (l - d + j + 1) by omega)
  linarith

/-- Up to a multiple of the square root of `l`, each further term of the series gives one more binary digit. -/
theorem approxMiss_spec {M : ℕ} (hg : g ≤ d + 1) (near : (d + 1) * (d + 1) ≤ M * (l + 1)) (p : ℕ) :
    let x := approxMiss (4 * M + p + 1) l g d
    miss l g d ≤ x ∧ x ≤ 1 ∧ x - miss l g d ≤ 1 / 2 ^ p := by
  rcases lt_or_ge l d with full | h
  · simp [approxMiss, miss_eq_zero full, full.not_ge]
  have decay (p : ℕ) : odds l g d (4 * M + p) ≤ odds l g d (4 * M) / 2 ^ p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ, ← div_div]
      exact (odds_succ_le hg near (Nat.le_add_right _ p)).trans (by linarith)
  have tail (N : ℕ) : ∑ j ∈ range (4 * M + p + N + 1), odds l g d j + odds l g d (4 * M + p + N) ≤
      ∑ j ∈ range (4 * M + p + 1), odds l g d j + odds l g d (4 * M + p) := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [sum_range_succ, ← add_assoc]
      linarith [odds_succ_le (j := 4 * M + p + N) hg near (by omega)]
  have term (j : ℕ) (le : j ≤ 4 * M + p) : odds l g d j ≤ ∑ j ∈ range (4 * M + p + 1), odds l g d j :=
    single_le_sum (fun j _ => odds_nonneg j) (mem_range_succ_iff.2 le)
  have part : ∑ j ∈ range (4 * M + p + 1), odds l g d j ≤ ∑ j ∈ range (4 * M + p + d + 1), odds l g d j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ => odds_nonneg j
  have tail := tail d
  rw [approxMiss, ite_eq_left h, ← inv_sum_odds h (N := 4 * M + p + d + 1) (by omega)]
  generalize ∑ j ∈ range (4 * M + p + 1), odds l g d j = head at *
  generalize ∑ j ∈ range (4 * M + p + d + 1), odds l g d j = whole at *
  have one : 1 ≤ head := term 0 (Nat.zero_le _)
  have pos : 0 < head := by linarith
  have rest : whole - head ≤ head / 2 ^ p := by
    linarith [decay p, odds_nonneg (l := l) (g := g) (d := d) (4 * M + p + d),
      div_le_div_of_nonneg_right (term (4 * M) (by omega)) (by positivity : (0 : ℚ) ≤ 2 ^ p)]
  refine ⟨inv_anti₀ pos part, inv_le_one_of_one_le₀ one, ?_⟩
  rw [inv_sub_inv pos.ne' (pos.trans_le part).ne']
  exact (div_le_div₀ (by positivity) rest pos (le_mul_of_one_le_right pos.le (one.trans part))).trans_eq (by field_simp)

end LossyFunctions.Permutable
