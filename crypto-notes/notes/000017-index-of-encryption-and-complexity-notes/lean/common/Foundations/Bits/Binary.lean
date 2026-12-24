import Foundations.Math.F2

/-! Numbers in binary. -/

noncomputable section

namespace Pke

/-- Digit `i` of the binary expansion of `n`. -/
def binDigit (n i : ℕ) : F2 := if n.testBit i then 1 else 0

/-- The lowest `b` binary digits of `n`. -/
def bin (b n : ℕ) : Fin b → F2 := fun i => binDigit n i

/-- The number whose binary digits are `x`. -/
def num {b : ℕ} (x : Fin b → F2) : ℕ := ∑ i, (x i).val * 2 ^ (i : ℕ)

theorem num_succ {b : ℕ} (x : Fin (b + 1) → F2) : num x = 2 ^ b * (x (Fin.last b)).val + num (Fin.init x) := by
  simp [num, Fin.sum_univ_castSucc, Fin.init, add_comm, mul_comm]
theorem num_lt {b : ℕ} (x : Fin b → F2) : num x < 2 ^ b := by
  induction b with
  | zero => simp [num]
  | succ b ih =>
    have := ih (Fin.init x)
    have := Nat.mul_le_mul_left (2 ^ b) (Nat.le_of_lt_succ (x (Fin.last b)).val_lt)
    rw [num_succ, pow_succ]
    omega
@[simp] theorem bin_num {b : ℕ} (x : Fin b → F2) : bin b (num x) = x := by
  induction b with
  | zero => exact Subsingleton.elim _ _
  | succ b ih =>
    ext i
    rw [bin, binDigit, num_succ, Nat.testBit_two_pow_mul_add _ (num_lt _)]
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last, lt_irrefl, ite_false, Nat.sub_self]
      generalize x (Fin.last b) = c
      decide +revert
    | cast i => simpa [bin, binDigit, Fin.init] using congrFun (ih (Fin.init x)) i
theorem num_injective {b : ℕ} : Function.Injective (num : (Fin b → F2) → ℕ) := Function.LeftInverse.injective bin_num
theorem num_bin_eq_mod (b n : ℕ) : num (bin b n) = n % 2 ^ b := by
  induction b with
  | zero => simp [num, Nat.mod_one]
  | succ b ih =>
    have digit : (bin (b + 1) n (Fin.last b)).val = n / 2 ^ b % 2 := by
      rw [bin, binDigit, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ b) with h | h <;> rw [h] <;> rfl
    rw [num_succ, digit, Nat.mod_pow_succ, ← ih, add_comm]
    rfl
theorem num_bin {b n : ℕ} (h : n < 2 ^ b) : num (bin b n) = n := by rw [num_bin_eq_mod, Nat.mod_eq_of_lt h]

/-- The lowest `b` binary digits of `n` are determined by `n` modulo `2 ^ b`. -/
theorem bin_mod (b n : ℕ) : bin b (n % 2 ^ b) = bin b n := by rw [← num_bin_eq_mod, bin_num]

theorem bin_injOn {b m n : ℕ} (hm : m < 2 ^ b) (hn : n < 2 ^ b) (e : bin b m = bin b n) : m = n := by
  rw [← num_bin hm, e, num_bin hn]

/-- The bijection between numbers below `2 ^ b` and their strings of `b` binary digits. -/
def binEquiv (b : ℕ) : Fin (2 ^ b) ≃ (Fin b → F2) where
  toFun n := bin b n
  invFun x := ⟨num x, num_lt x⟩
  left_inv n := Fin.ext (num_bin n.2)
  right_inv := bin_num

/-- A comparison of two binary numbers is settled by the top digits when these differ, and otherwise by
the remaining digits. -/
theorem ite_num_lt_succ {b : ℕ} (x y : Fin (b + 1) → F2) : (if num x < num y then 1 else 0 : F2) =
    (x (Fin.last b) + 1) * y (Fin.last b) +
      (if num (Fin.init x) < num (Fin.init y) then 1 else 0) * (x (Fin.last b) + y (Fin.last b) + 1) := by
  have hx := num_lt (Fin.init x)
  have hy := num_lt (Fin.init y)
  rw [num_succ x, num_succ y]
  rcases F2.eq_zero_or_one (x (Fin.last b)) with h | h <;> rcases F2.eq_zero_or_one (y (Fin.last b)) with h' | h' <;>
    simp only [h, h', ZMod.val_zero, ZMod.val_one] <;> split_ifs <;> first | rfl | omega

end Pke
