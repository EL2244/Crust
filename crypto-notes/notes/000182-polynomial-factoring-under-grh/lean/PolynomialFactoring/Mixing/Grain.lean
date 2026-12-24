import PolynomialFactoring.Rank.Fix
import PolynomialFactoring.Mixing.Sums

/-!
# The scale of Section 11

All the exponents of this section are multiples of `1/60`, so its estimates are comparisons between whole powers of
`grain Ω = n ^ (1/60)`, which the following files write `ν`. One grain absorbs any bounded power of the slack `K`.
-/

noncomputable section

namespace PolynomialFactoring

open BigOperators Classical Finset

variable (Ω : Type) [Fintype Ω]

/-- The sixtieth root of the number of points. -/
def grain : ℝ := size Ω ^ (1 / 60 : ℝ)

theorem grain_pow (c : ℕ) : grain Ω ^ c = size Ω ^ (c / 60 : ℝ) := by
  rw [grain, ← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ size Ω from Nat.cast_nonneg _)]
  congr 1
  ring

theorem size_eq : size Ω = grain Ω ^ 60 := by
  rw [grain_pow, show ((60 : ℕ) / 60 : ℝ) = 1 by norm_num, Real.rpow_one]

variable {Ω}

theorem mean_eq (f : Ω → ℝ) : 𝔼 x, f x = (∑ x, f x) / size Ω := Fintype.expect_eq_sum_div_card f

theorem sum_eq_size_mul_mean (f : Ω → ℝ) : ∑ x, f x = size Ω * 𝔼 x, f x := (Fintype.card_mul_expect f).symm

theorem card_le_size (s : Finset Ω) : #s ≤ size Ω := Nat.cast_le.2 (card_le_univ s)

theorem card_le_size_sq (s : Finset (Ω × Ω)) : #s ≤ size Ω ^ 2 := by
  have := card_le_univ s
  rw [Fintype.card_prod] at this
  rw [size, sq]
  exact_mod_cast this

theorem sum_le_size_mul {f : Ω → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : ∑ x, f x ≤ size Ω * c :=
  sum_le_card_mul fun x _ => h x

namespace Coloring

section
variable (M : Coloring Ω)
include M

theorem mul_slack_pow_lt_grain (k : ℕ) (h : k ≤ 1000 := by omega) : 1000 * slack Ω ^ k < grain Ω := by
  have : (k : ℝ) ≤ 1000 := by exact_mod_cast h
  refine lt_of_le_of_lt ?_ (M.slack_pow_lt (k + 1) (e := 1 / 60) (by push_cast; linarith))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right M.le_slack (pow_pos M.slack_pos k).le

theorem slack_pow_le_grain (k : ℕ) (h : k ≤ 1000 := by omega) : slack Ω ^ k ≤ grain Ω := by
  linarith [M.mul_slack_pow_lt_grain k, pow_pos M.slack_pos k]

theorem slack_le_grain : slack Ω ≤ grain Ω := by simpa using M.slack_pow_le_grain 1

theorem le_grain : 1000 ≤ grain Ω := M.le_slack.trans M.slack_le_grain

theorem grain_pos : 0 < grain Ω := by linarith [M.le_grain]

/-- A higher power of the grain absorbs a constant factor. -/
theorem mul_grain_pow_le (i j : ℕ) (h : i < j := by omega) : 1000 * grain Ω ^ i ≤ grain Ω ^ j :=
  calc 1000 * grain Ω ^ i ≤ grain Ω * grain Ω ^ i := mul_le_mul_of_nonneg_right M.le_grain (pow_pos M.grain_pos i).le
    _ = grain Ω ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ grain Ω ^ j := pow_le_pow_right₀ (by linarith [M.le_grain]) h

theorem abs_mean_le_one {f : Ω → ℝ} (h : ∀ x, |f x| ≤ 1) : |𝔼 x, f x| ≤ 1 := by
  rw [mean_eq, abs_div, abs_of_pos M.size_pos, div_le_iff₀ M.size_pos, mul_comm]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_size_mul h)

theorem abs_mean_le {f : Ω → ℝ} (i j : ℕ) (total : i + j = 60) (h : |∑ x, f x| ≤ grain Ω ^ j) :
    grain Ω ^ i * |𝔼 x, f x| ≤ 1 := by
  rw [mean_eq, abs_div, abs_of_pos M.size_pos, ← mul_div_assoc, div_le_one M.size_pos, size_eq, ← total, pow_add]
  exact mul_le_mul_of_nonneg_left h (pow_pos M.grain_pos i).le
end

variable {M : Coloring Ω} {A B : Type} [Fintype A] [Coding Ω A] [Coding Ω B] {a : A} {b : B}

/-- An invariant function that vanishes outside one type is a multiple of its indicator. -/
theorem Invariant.eq_ite {f : A → ℝ} (hf : M.Invariant b f) (support : ∀ x ∉ M.tp a b, f x = 0) (x : A) :
    f x = if x ∈ M.tp a b then f a else 0 := by
  split_ifs with h
  exacts [(hf (mem_tp.1 h)).symm, support x h]

theorem Invariant.sum_eq_card_mul {f : A → ℝ} (hf : M.Invariant b f) (support : ∀ x ∉ M.tp a b, f x = 0) :
    ∑ x, f x = #(M.tp a b) * f a := by
  rw [sum_congr rfl fun x _ => hf.eq_ite support x, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

/-! A type of rank one has `n` elements, give or take a grain. -/

variable [M.Short 50 A] [M.Short 50 B]

theorem grain_pow_le_card_tp (one : M.rk a b = 1) : grain Ω ^ 59 ≤ #(M.tp a b) := by
  have large := (invariant_tp (M := M) a b).pow_rk_le (M.self_mem_tp a b)
  rw [one, pow_one, size_eq, pow_succ' _ 59] at large
  exact le_of_mul_le_mul_left (large.trans (mul_le_mul_of_nonneg_right M.slack_le_grain (Nat.cast_nonneg _)))
    M.grain_pos

theorem card_tp_le_grain_pow (one : M.rk a b = 1) : #(M.tp a b) ≤ grain Ω ^ 61 := by
  refine (card_le_of_rk_le (M := M) (b := b) fun _ h => ((mem_tp.1 h).rk_eq.symm.trans one).le).trans ?_
  rw [pow_one, size_eq, pow_succ' _ 60]
  exact mul_le_mul_of_nonneg_right M.slack_le_grain (pow_pos M.grain_pos 60).le

end Coloring

end PolynomialFactoring
