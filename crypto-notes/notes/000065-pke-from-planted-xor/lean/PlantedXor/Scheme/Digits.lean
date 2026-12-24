import Shared.Complexity.PolyTime.Tactic

/-! # Powers of `n` as powers of `q`

To give matrices of side `n` an index of `l` digits, take for `q` the first power of two above the `l`-th root of `n`. -/

noncomputable section
namespace PlantedXor
open Complexity Filter

/-- The number of bits in a digit, if `n` is to have `l` digits. -/
def digitFor (l n : ℕ) : ℕ := Nat.log 2 n / l + 1

theorem le_pow_digitFor {l : ℕ} (pos : 0 < l) (n : ℕ) : n ≤ (2 ^ digitFor l n) ^ l := by
  rw [← pow_mul, mul_comm]
  exact (Nat.lt_pow_succ_log_self one_lt_two n).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_mul_div_succ _ pos))

theorem eventually_pow_digitFor_le (l : ℕ) : ∀ᶠ n in atTop, (2 ^ digitFor (l + 1) n) ^ l ≤ n := by
  filter_upwards [eventually_ge_atTop (2 ^ (l * (l + 1))), eventually_gt_atTop 0] with n large pos
  have many : l ≤ Nat.log 2 n / (l + 1) := (Nat.le_div_iff_mul_le l.succ_pos).2 (Nat.le_log_of_pow_le one_lt_two large)
  have le := Nat.div_mul_le_self (Nat.log 2 n) (l + 1)
  rw [← pow_mul, digitFor]
  exact (Nat.pow_le_pow_right two_pos (by linarith)).trans (Nat.pow_log_le_self 2 pos.ne')

theorem ptime_two_pow_digitFor (l : ℕ) : PTime enc fun n => 2 ^ digitFor l n := by
  have bound : PTime enc fun n : ℕ => (n + 1) * 2 := by ptime
  refine PTime.powNat (.const 2) (by unfold digitFor; ptime) (bound.pbound.of_le fun n => ?_)
  exact Nat.mul_le_mul_right 2 ((Nat.pow_le_pow_right two_pos (Nat.div_le_self _ l)).trans (Nat.pow_log_le_add_one 2 n))

variable {n q l j : ℕ} {a b : ℝ}

theorem rpow_le_digits (pos : 0 < q) (le : n ≤ q ^ l) (nonneg : 0 ≤ a) (h : l * a ≤ j) : (n : ℝ) ^ a ≤ (q ^ j : ℕ) := calc
  _ ≤ ((q : ℝ) ^ l) ^ a := by gcongr; exact_mod_cast le
  _ = (q : ℝ) ^ (l * a) := (Real.rpow_natCast_mul q.cast_nonneg l a).symm
  _ ≤ (q : ℝ) ^ (j : ℝ) := by gcongr; exact_mod_cast pos
  _ = _ := by norm_cast

theorem digits_le_rpow (pos : 0 < q) (le : q ^ l ≤ n) (nonneg : 0 ≤ b) (h : j ≤ l * b) : (q ^ j : ℕ) ≤ (n : ℝ) ^ b := calc
  _ = (q : ℝ) ^ (j : ℝ) := by norm_cast
  _ ≤ (q : ℝ) ^ (l * b) := by gcongr; exact_mod_cast pos
  _ = ((q : ℝ) ^ l) ^ b := Real.rpow_natCast_mul q.cast_nonneg l b
  _ ≤ _ := by gcongr; exact_mod_cast le

theorem le_pow_of_rpow_le (pos : 0 < n) (le : (n : ℝ) ^ a ≤ q) (h : 1 ≤ a * j) : n ≤ q ^ j := by
  rify
  calc (n : ℝ) ≤ (n : ℝ) ^ (a * j) := Real.self_le_rpow_of_one_le (mod_cast pos) h
    _ = ((n : ℝ) ^ a) ^ j := Real.rpow_mul_natCast n.cast_nonneg a j
    _ ≤ _ := by gcongr

/-- Between any two real powers of `n` there is a number that can be computed. -/
theorem exists_ptime_between (nonneg : 0 ≤ a) (lt : a < b) :
    ∃ f : ℕ → ℕ, PTime enc f ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ f n ∧ f n ≤ (n : ℝ) ^ b := by
  obtain ⟨l, fine⟩ := exists_nat_ge ((a + 1) / (b - a))
  rw [div_le_iff₀ (sub_pos.2 lt)] at fine
  refine ⟨_, (ptime_two_pow_digitFor (l + 1)).powConst ⌈(l + 1 : ℕ) * a⌉₊, (eventually_pow_digitFor_le l).mono fun n le =>
    ⟨rpow_le_digits (Nat.two_pow_pos _) (le_pow_digitFor l.succ_pos n) nonneg (Nat.le_ceil _),
      digits_le_rpow (Nat.two_pow_pos _) le (by linarith) ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)⟩⟩
  push_cast
  linarith

end PlantedXor
