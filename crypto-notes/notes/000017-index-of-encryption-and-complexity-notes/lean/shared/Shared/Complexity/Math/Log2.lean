import Shared.Complexity.Math.Sizes

/-! Inequalities on the logarithm to base two. -/

noncomputable section

namespace Complexity

variable {x y k : ℕ}

theorem log2_mono (h : x ≤ y) : x.log2 ≤ y.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h

theorem clog_le_log2_succ (x : ℕ) : Nat.clog 2 x ≤ x.log2 + 1 := Nat.clog_le_of_le_pow Nat.lt_log2_self.le

theorem le_two_pow_of_log2_lt (h : x.log2 < k) : x ≤ 2 ^ k :=
  Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos h)

theorem pow_le_two_pow_log2 (x k : ℕ) : x ^ k ≤ 2 ^ ((x.log2 + 1) * k) := pow_le_pow_mul Nat.lt_log2_self.le k

/-- If `2 q c ≤ A` and `l = A log t`, then the saving `2 ^ (l / q)` absorbs the polynomial factor `t ^ c`. -/
theorem two_pow_sub_div_mul_pow_le {q c A t : ℕ} (hq : 0 < q) (hA : 2 * q * c ≤ A) (ht : 2 ≤ t) :
    2 ^ (A * t.log2 - A * t.log2 / q) * t ^ c ≤ 2 ^ (A * t.log2) := by
  have log : 1 ≤ t.log2 := (Nat.le_log2 (by omega)).2 ht
  have saving : (t.log2 + 1) * c ≤ A * t.log2 / q := (Nat.le_div_iff_mul_le hq).2 <|
    calc _ ≤ 2 * t.log2 * c * q := by gcongr; omega
      _ = 2 * q * c * t.log2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hA
  calc _ ≤ _ * 2 ^ (A * t.log2 / q) :=
        Nat.mul_le_mul_left _ ((pow_le_two_pow_log2 t c).trans (Nat.pow_le_pow_right two_pos saving))
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self ..)]

theorem log2_le_of_le_pow (h : x ≤ y ^ k) : x.log2 ≤ (y.log2 + 1) * k := by
  simpa using log2_mono (h.trans (pow_le_two_pow_log2 y k))

/-- For positive `x` there is a power of two above `x` and at most `2 * x`. -/
theorem exists_lt_two_pow_le (h : 0 < x) : ∃ k, x < 2 ^ k ∧ 2 ^ k ≤ 2 * x :=
  ⟨x.log2 + 1, Nat.lt_log2_self, Nat.pow_succ' ▸ Nat.mul_le_mul_left 2 (Nat.log2_self_le h.ne')⟩

end Complexity
