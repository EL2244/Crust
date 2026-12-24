import Mathlib
import Foundations.Extra

/-! The sequence `nu` gives the logarithms of the field sizes along the stages. Each stage multiplies the excess
over 3m by at most 1 - 1/m, so m stages at least halve it (`nu_halve`). This bounds the late terms by 4m (`nu_le`)
and also bounds the partial sums (`sum_nu_le`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

/-- The logarithm of the field size at each stage. -/
def nu (m ν₀ : ℕ) : ℕ → ℕ
  | 0 => ν₀
  | r + 1 => nu m ν₀ r - nu m ν₀ r / m + 2

variable {m ν₀ : ℕ} (hm : 1 ≤ m)
include hm

/-- One stage scales the value by 1 - 1 / m and adds 2, up to rounding. -/
theorem mul_nu_succ (r : ℕ) : (m - 1) * nu m ν₀ r + 2 * m ≤ m * nu m ν₀ (r + 1) ∧
    m * nu m ν₀ (r + 1) ≤ (m - 1) * nu m ν₀ r + 3 * m := by
  have lower := Nat.mul_div_le (nu m ν₀ r) m
  have upper := Nat.lt_mul_div_succ (nu m ν₀ r) hm
  have le := Nat.div_le_self (nu m ν₀ r) m
  rw [nu, mul_add, Nat.mul_sub, Nat.sub_one_mul]
  rw [mul_add] at upper
  have := Nat.le_mul_of_pos_left (nu m ν₀ r) hm
  omega

theorem positions_le (r : ℕ) : m * 2 ^ m * 2 ^ ((m - 1) * nu m ν₀ r) ≤ 2 ^ (m * nu m ν₀ (r + 1)) :=
  calc m * 2 ^ m * 2 ^ ((m - 1) * nu m ν₀ r) ≤ 2 ^ m * 2 ^ m * 2 ^ ((m - 1) * nu m ν₀ r) := by
        gcongr
        exact Nat.lt_two_pow_self.le
    _ = 2 ^ ((m - 1) * nu m ν₀ r + 2 * m) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (mul_nu_succ hm r).1

variable (h₀ : 2 * m ≤ ν₀)
include h₀

theorem le_nu (r : ℕ) : 2 * m ≤ nu m ν₀ r := by
  induction r with
  | zero => exact h₀
  | succ r ih =>
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ (mul_nu_succ hm r).1) hm
    have := Nat.mul_le_mul_left (m - 1) ih
    have := Nat.le_mul_of_pos_left (2 * m) hm
    rw [Nat.sub_one_mul m (2 * m)] at *
    omega

theorem nu_antitone : Antitone (nu m ν₀) := antitone_nat_of_succ_le fun r => by
  have := (Nat.le_div_iff_mul_le hm).2 (le_nu hm h₀ r)
  have := Nat.div_le_self (nu m ν₀ r) m
  rw [nu]
  omega

theorem nu_contract (r : ℕ) : m * (nu m ν₀ (r + 1) - 3 * m) + (nu m ν₀ r - 3 * m) ≤ m * (nu m ν₀ r - 3 * m) := by
  have := (mul_nu_succ (ν₀ := ν₀) hm r).2
  have := nu_antitone hm h₀ r.le_succ
  have := Nat.le_mul_of_pos_left (nu m ν₀ r - 3 * m) hm
  rcases le_total (nu m ν₀ r) (3 * m) with le | le
  · rw [Nat.sub_eq_zero_of_le le, Nat.sub_eq_zero_of_le (le_trans ‹_› le)]
    rfl
  · have := Nat.le_mul_of_pos_left (nu m ν₀ r) hm
    have := Nat.mul_le_mul_left m le
    rw [Nat.sub_one_mul] at *
    simp only [Nat.mul_sub] at *
    omega

theorem sum_nu_le (k : ℕ) : ∑ r ∈ range k, nu m ν₀ r ≤ m * ν₀ + 3 * m * k := by
  have telescope : ∑ r ∈ range k, nu m ν₀ r + m * (nu m ν₀ k - 3 * m) ≤ m * (ν₀ - 3 * m) + 3 * m * k := by
    induction k with
    | zero => simp [nu]
    | succ k ih =>
      have := nu_contract hm h₀ k
      rw [sum_range_succ, mul_add_one]
      omega
  have := Nat.mul_le_mul_left m (Nat.sub_le ν₀ (3 * m))
  omega

/-- After m stages the excess over 3 m is at most half of what it was. -/
theorem nu_halve (r : ℕ) : 2 * (nu m ν₀ (r + m) - 3 * m) ≤ nu m ν₀ r - 3 * m := by
  have key (j : ℕ) : (j + m) * (nu m ν₀ (r + j) - 3 * m) ≤ m * (nu m ν₀ r - 3 * m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := nu_contract hm h₀ (r + j)
      have := Nat.mul_le_mul_left (j + 1) (Nat.sub_le_sub_right (nu_antitone hm h₀ (r + j).le_succ) (3 * m))
      rw [← add_assoc]
      simp only [add_mul, one_mul, Nat.succ_eq_add_one] at *
      omega
  refine Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) (key m)) hm

theorem nu_le {L r : ℕ} (hL : ν₀ ≤ m * 2 ^ L) (hr : m * L ≤ r) : nu m ν₀ r ≤ 4 * m := by
  have key (j : ℕ) : (nu m ν₀ (m * j) - 3 * m) * 2 ^ j ≤ ν₀ := by
    induction j with
    | zero => simp [nu]
    | succ j ih =>
      refine le_trans ?_ ((Nat.mul_le_mul_right _ (nu_halve hm h₀ (m * j))).trans ih)
      rw [mul_add_one]
      exact le_of_eq (by ring)
  have := Nat.le_of_mul_le_mul_right ((key L).trans hL) (Nat.two_pow_pos L)
  have := nu_antitone hm h₀ hr
  omega

end Pke.Kdm
