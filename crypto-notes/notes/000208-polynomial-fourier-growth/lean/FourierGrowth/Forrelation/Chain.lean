import FourierGrowth.Forrelation.Rounding
import FourierGrowth.Forrelation.Grid
/-!
# The hard distribution

Each pair of neighbouring strings shares a random *signal* X, a vector with independent entries in [-1, 1]. The earlier
string is multiplied by X, and the later one by the *echo* sin(HX), where H is the Fourier transform; the sine only
serves to keep the entries in [-1, 1]. The first string has no earlier neighbour, and is multiplied by a given vector
`y` instead. Finally all strings are rounded to bits.

For `y = 1` the strings are forrelated, and for `y = 0` the first of them is uniform and they are not.
-/
noncomputable section
namespace FourierGrowth.Forrelation
open Finset Function Real

/-- The randomness that two neighbouring strings share: one point of the grid for each entry. -/
abbrev Source (α : Type) [Fintype α] := α → Grid (fine α)

variable {α β : Type} [Fintype α] (H : α → α → ℝ)

/-- The signal X. -/
def signal (X : Source α) (a : α) : ℝ := point (X a)

/-- The echo sin(HX). -/
def echo (X : Source α) (b : α) : ℝ := sin (∑ a, H b a * signal X a)

/-- The chain of `k + 1` strings. Each is drawn from its real vector by `draw`, which is `rounding` for the inputs and
`restriction` for the first stage of their rounding. -/
def chain (draw : (α → ℝ) → Law β) : (k : ℕ) → (y : α → ℝ) → Law (Fin (k + 1) → β)
  | 0, y => (draw y).map fun z => Fin.cons z Fin.elim0
  | k + 1, y => (unif (Source α)).bind fun X => (draw (y * signal X)).bind fun z =>
      (chain draw k (echo H X)).map fun rest => Fin.cons z rest

theorem inBox_signal (X : Source α) : InBox (signal X) := fun _ => abs_point_le _

theorem inBox_echo (X : Source α) : InBox (echo H X) := fun _ => abs_sin_le_one _

variable [DecidableEq α] {H} {η : ℝ}

/-- One entry of the signal has little effect on each entry of the echo. -/
theorem step_echo (hH : ∀ a b, |H a b| = η) (hη : η ≤ 1) (X : Source α) (a : α) (j : Grid (fine α))
    (near : |point j - signal X a| ≤ 1 / fine α) :
    Step (1 / fine α * η) (echo H X) (echo H (update X a j)) := by
  have nonneg : 0 ≤ η := hH a a ▸ abs_nonneg _
  have pos : (0 : ℝ) < fine α := Nat.cast_pos.2 (fine_pos a)
  refine ⟨inBox_echo H _, inBox_echo H _, mul_nonneg (one_div_pos.2 pos).le nonneg, ?_, fun b => ?_⟩
  · rwa [← mul_assoc, mul_one_div_cancel pos.ne', one_mul]
  · refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [← sum_sub_distrib, sum_eq_single_of_mem a (mem_univ a) fun c _ ne => by simp [signal, update_of_ne ne],
      ← mul_sub, abs_mul, hH, mul_comm, signal, update_self]
    exact mul_le_mul_of_nonneg_right near nonneg

/-! ## The correlation of signal and echo

Let H have the entries ±η. Were the signal made of signs, the mean of X_a sin(HX)_b would be ±sin η (cos η)^(N-1), which
is about e^(-1/2) H_ba. The factor e^(-1/2) = 0.6065... is just above the threshold 3/5 of Forrelation. This is why the
grid, the rounding and the estimates below may each lose only a thousandth. -/

theorem le_sin_of_small {t : ℝ} (nonneg : 0 ≤ t) (small : t ≤ 1 / 16) : 999 / 1000 * t ≤ sin t := by
  linarith [sin_ge_sub_cube nonneg, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg small 2) nonneg]

/-- The entry X_a itself contributes nearly η. -/
theorem le_ex_point_mul_sin {N : ℕ} (hN : 0 < N) (pos : 0 < η) (hη : η ≤ 1 / 16) :
    998 / 1000 * η ≤ (unif (Grid N)).ex fun j => point j * sin (η * point j) := by
  have each (j : Grid N) : 999 / 1000 * η * point j ^ 2 ≤ point j * sin (η * point j) := by
    have sine := le_sin_of_small (mul_nonneg pos.le (abs_nonneg _))
      ((mul_le_of_le_one_right pos.le (abs_point_le j)).trans hη)
    have : 999 / 1000 * η * |point j| ^ 2 ≤ |point j| * sin (η * |point j|) := by
      linarith [mul_le_mul_of_nonneg_left sine (abs_nonneg (point j))]
    rcases abs_choice (point j) with h | h <;> simpa [h] using this
  refine le_trans ?_ (Law.ex_mono _ each)
  rw [Law.ex_const_mul]
  linarith [mul_le_mul_of_nonneg_left (le_ex_sq hN) pos.le]

/-- The n = 1/η² cosines multiply to nearly e^(-1/2). We take them in 256 groups. -/
theorem le_ex_cos_pow {N n : ℕ} (pos : 0 < η) (hη : η ≤ 1) (unit : n * η ^ 2 = 1) (dvd : 256 ∣ n) :
    606 / 1000 ≤ ((unif (Grid N)).ex fun j => cos (η * point j)) ^ (n - 1) := by
  have sq : η ^ 2 ≤ 1 := pow_le_one₀ pos.le hη
  have near : 1 - η ^ 2 / 2 ≤ (unif (Grid N)).ex fun j => cos (η * point j) := Law.const_le_ex _ fun j => by
    have := mul_le_of_le_one_right (sq_nonneg η) ((sq_le_one_iff_abs_le_one _).2 (abs_point_le j))
    exact le_trans (by linarith) one_sub_sq_div_two_le_cos
  obtain ⟨q, rfl⟩ := dvd
  push_cast at unit
  have group : 511 / 512 ≤ (1 - η ^ 2 / 2) ^ q := le_trans (by linarith) (one_sub_mul_le_one_sub_pow (by linarith) q)
  calc (606 / 1000 : ℝ) ≤ (511 / 512) ^ 256 := by norm_num
    _ ≤ (1 - η ^ 2 / 2) ^ (256 * q) := (pow_le_pow_left₀ (by norm_num) group 256).trans_eq (pow_mul' _ _ _).symm
    _ ≤ (1 - η ^ 2 / 2) ^ (256 * q - 1) :=
      pow_le_pow_of_le_one (by linarith) (by linarith [sq_nonneg η]) (Nat.sub_le _ 1)
    _ ≤ _ := pow_le_pow_left₀ (by linarith) near _

/-- The correlations of signal and echo are the entries of H, times nearly e^(-1/2). -/
theorem exists_correlation (hH : ∀ a b, |H a b| = η) (pos : 0 < η) (hη : η ≤ 1 / 16) (unit : Fintype.card α * η ^ 2 = 1)
    (dvd : 256 ∣ Fintype.card α) :
    ∃ κ ≥ (604 / 1000 : ℝ), ∀ a b, ((unif (Source α)).ex fun X => signal X a * echo H X b) = κ * H b a := by
  have hN : 0 < fine α := Nat.mul_pos (Nat.pos_of_ne_zero fun h => by simp [h] at unit) (by norm_num)
  let s := (unif (Grid (fine α))).ex fun j => point j * sin (η * point j)
  let c := (unif (Grid (fine α))).ex fun j => cos (η * point j)
  refine ⟨s / η * c ^ (Fintype.card α - 1), ?_, fun a b => ?_⟩
  · have sine : 998 / 1000 ≤ s / η := (le_div_iff₀ pos).2 (le_ex_point_mul_sin hN pos hη)
    have cosines : 606 / 1000 ≤ c ^ (Fintype.card α - 1) := le_ex_cos_pow pos (by linarith) unit dvd
    exact le_trans (by norm_num) (mul_le_mul sine cosines (by norm_num) (by linarith))
  · have sign (a : α) := (abs_eq pos.le).1 (hH b a)
    refine (ex_point_mul_sin (H b) a).trans ?_
    rw [prod_congr rfl (g := fun _ => c) fun a _ => by rcases sign a with h | h <;> simp [h, c],
      prod_const, card_erase_of_mem (mem_univ a), card_univ, mul_right_comm]
    rcases sign a with h | h <;> simp [h, s, Law.ex_neg, pos.ne']

end FourierGrowth.Forrelation
