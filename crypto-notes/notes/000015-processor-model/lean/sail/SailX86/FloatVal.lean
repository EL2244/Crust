import SailX86.Float
import X86.X86Ext
/-! # Sums, products and fused products of doubles -/
namespace SailX86.Fp
open Isa Float.Model Float.Model.UnpackedFloat Format X86Ext
set_option exponentiation.threshold 3000

theorem apply_neg (s : Sign) (m : Int) : (-s).apply m = -s.apply m := by cases s; exact (Int.neg_neg m).symm; rfl
theorem apply_mul (s r : Sign) (m n : Int) : (s * r).apply (m * n) = s.apply m * r.apply n := by
  cases s <;> cases r; exact (Int.neg_mul_neg ..).symm; exact Int.neg_mul_eq_neg_mul ..; exact Int.neg_mul_eq_mul_neg ..; rfl
theorem apply_scale (s : Sign) (m n : Int) : s.apply (m * n) = s.apply m * n := by cases s; exact Int.neg_mul_eq_neg_mul ..; rfl
theorem fma_finite {a b c : W} (h : F64.fmaOk np nc a b c = true) : (F64.plain a ∧ F64.plain b ∧ F64.plain c) ∧ F64.fma np nc a b c =
    F64.round (((F64.neg a ^^ F64.neg b) ^^ np) && (F64.neg c ^^ nc)) ((if np then -(F64.val a * F64.val b) else F64.val a * F64.val b) + (if nc then -F64.val c else F64.val c) * 2 ^ 1074) 1074 := by
  simp only [F64.fmaOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨x, y⟩, z⟩, -⟩, -⟩ := h
  refine ⟨⟨x, y, z⟩, ?_⟩
  simp only [F64.fma, unpacked x, unpacked y, unpacked z, Bool.false_eq_true, if_false, Bool.or_self]
theorem finite_of (h : F64.plain a = true) : (double a).isFinite = true := by
  obtain ⟨-, -, s, -, ⟨e, -⟩ | ⟨_, _, _, e, -⟩⟩ := unpacked h <;> rw [double, e] <;> rfl
/-- x has the sign s and the value v, in units of 2^-1074 -/
def Worth (x : UnpackedFloat) (s : Bool) (v : Int) : Prop := minus (parts x).1 = s ∧ ∃ j : Nat, (parts x).2.2 = j - 1074 ∧ v = (parts x).2.1 * 2 ^ j
theorem worth (h : F64.plain a = true) : Worth (double a) (F64.neg a) (F64.val a) := by
  obtain ⟨-, -, s, q, ⟨e, v⟩ | ⟨_, j, _, e, -, -, v⟩⟩ := unpacked h <;> rw [double, e]
  · exact ⟨q, 1074, rfl, v.trans (Int.zero_mul _).symm⟩
  · exact ⟨q, j, rfl, v⟩
theorem worth_neg (h : F64.plain a = true) : Worth (double a).neg (!F64.neg a) (-F64.val a) := by
  obtain ⟨-, -, s, q, ⟨e, v⟩ | ⟨_, j, _, e, -, -, v⟩⟩ := unpacked h <;> rw [double, e, ← q, v]
  · exact ⟨by cases s <;> rfl, 1074, rfl, (Int.zero_mul _).symm⟩
  · exact ⟨by cases s <;> rfl, j, rfl, by rw [← Int.neg_mul, ← apply_neg]; rfl⟩
theorem pack_fused (a : Worth x s u) (b : Worth y t v) (c : Worth z r w) : pack binary64 (fused x y z) = F64.round ((s ^^ t) && r) (u * v + w * 2 ^ 1074) 1074 := by
  obtain ⟨rfl, i, e1, rfl⟩ := a; obtain ⟨rfl, j, e2, rfl⟩ := b; obtain ⟨rfl, k, e3, rfl⟩ := c
  unfold fused
  generalize parts x = X, parts y = Y, parts z = Z at *
  obtain ⟨s, m, e⟩ := X; obtain ⟨t, n, f⟩ := Y; obtain ⟨u, l, g⟩ := Z
  dsimp only at *; subst e f g
  rw [pack_normalize (j := min (i + j) (k + 1074)) (t := 1074) _ (by omega)]
  congr 1
  · cases s <;> cases t <;> cases u <;> rfl
  · rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc _ (2 ^ _), Int.mul_assoc l, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add, Int.mul_assoc m (2 ^ i), Int.mul_left_comm (2 ^ i), ← Int.pow_add, Int.mul_assoc m]
    congr 3; (congr 1; omega); omega
theorem fmadd_eq (h : F64.fmaOk false false a b c = true) : pack binary64 (fused (double a) (double b) (double c)) = F64.fma false false a b c := by
  obtain ⟨⟨x, y, z⟩, e⟩ := fma_finite h; rw [e, pack_fused (worth x) (worth y) (worth z)]; simp
theorem fmsub_eq (h : F64.fmaOk false true a b c = true) : pack binary64 (fused (double a) (double b) (double c).neg) = F64.fma false true a b c := by
  obtain ⟨⟨x, y, z⟩, e⟩ := fma_finite h; rw [e, pack_fused (worth x) (worth y) (worth_neg z)]; simp
theorem fnmadd_eq (h : F64.fmaOk true false a b c = true) : pack binary64 (fused (double a).neg (double b) (double c)) = F64.fma true false a b c := by
  obtain ⟨⟨x, y, z⟩, e⟩ := fma_finite h; rw [e, pack_fused (worth_neg x) (worth y) (worth z)]; simp [Int.neg_mul]
theorem fnmsub_eq (h : F64.fmaOk true true a b c = true) : pack binary64 (fused (double a).neg (double b) (double c).neg) = F64.fma true true a b c := by
  obtain ⟨⟨x, y, z⟩, e⟩ := fma_finite h; rw [e, pack_fused (worth_neg x) (worth y) (worth_neg z)]; simp [Int.neg_mul]

theorem zero_round (s : Sign) : pack binary64 (.zero s) = F64.round (minus s) 0 t := by simp only [F64.round, if_true]; exact components s 0 0 (by decide)
theorem aligned (s : Sign) (m i j : Nat) : s.apply (decreaseExponent m (i - 1074) (min (i - 1074 : Int) (j - 1074))).1 * 2 ^ (min i j + 1074) = s.apply m * 2 ^ i * 2 ^ 1074 := by
  simp only [decreaseExponent, Nat.shiftLeft_eq, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, apply_scale, Int.mul_assoc, ← Int.pow_add]
  rw [show ((i : Int) - 1074 - min ((i : Int) - 1074) ((j : Int) - 1074)).toNat + (min i j + 1074) = i + 1074 by omega]
theorem round_sign (h : v ≠ 0) : F64.round z v t = F64.round z' v t := by simp only [F64.round, h, if_false]
theorem add_eq (h : F64.fmaOk false false a 0x3ff0000000000000 b = true) : pack binary64 (add binary64 (double a) (double b)) = F64.fma false false a 0x3ff0000000000000 b := by
  obtain ⟨⟨x, -, y⟩, e⟩ := fma_finite h
  rw [e, show F64.val 0x3ff0000000000000 = 2 ^ 1074 by decide +kernel, show F64.neg 0x3ff0000000000000 = false by decide]
  obtain ⟨-, -, s, p, ⟨e1, v1⟩ | ⟨m, i, _, e1, a1, a2, v1⟩⟩ := unpacked x <;> obtain ⟨-, -, r, q, ⟨e2, v2⟩ | ⟨n, j, _, e2, b1, b2, v2⟩⟩ := unpacked y <;>
    simp only [double, e1, e2, v1, v2, ← p, ← q, UnpackedFloat.add, Bool.false_eq_true, if_false, Int.zero_mul, Int.zero_add, Int.add_zero]
  · cases s <;> cases r <;> exact zero_round _
  · exact pack_self _ _ _ b1 b2
  · exact pack_self _ _ _ a1 a2
  · rw [pack_normalize (j := min i j + 1074) (t := 1074) _ (by omega), Int.add_mul, aligned, Int.min_comm, Nat.min_comm, aligned]
    by_cases z : s.apply m * 2 ^ i * 2 ^ 1074 + r.apply n * 2 ^ j * 2 ^ 1074 = 0
    · congr 1; cases s <;> cases r <;> try rfl
      have := Int.mul_pos (Int.mul_pos (show 0 < (m : Int) by omega) (Int.pow_pos (m := i) (show 0 < 2 by decide))) (Int.pow_pos (m := 1074) (show 0 < 2 by decide))
      have := Int.mul_pos (Int.mul_pos (show 0 < (n : Int) by omega) (Int.pow_pos (m := j) (show 0 < 2 by decide))) (Int.pow_pos (m := 1074) (show 0 < 2 by decide))
      simp only [Sign.apply, Int.neg_mul] at z; omega
    · exact round_sign z
theorem sub_eq (h : F64.fmaOk false true a 0x3ff0000000000000 b = true) : pack binary64 (sub binary64 (double a) (double b)) = F64.fma false true a 0x3ff0000000000000 b := by
  obtain ⟨⟨x, -, y⟩, e⟩ := fma_finite h
  rw [e, show F64.val 0x3ff0000000000000 = 2 ^ 1074 by decide +kernel, show F64.neg 0x3ff0000000000000 = false by decide]
  obtain ⟨-, -, s, p, ⟨e1, v1⟩ | ⟨m, i, _, e1, a1, a2, v1⟩⟩ := unpacked x <;> obtain ⟨-, -, r, q, ⟨e2, v2⟩ | ⟨n, j, _, e2, b1, b2, v2⟩⟩ := unpacked y <;>
    simp only [double, e1, e2, v1, v2, ← p, ← q, UnpackedFloat.sub, Bool.false_eq_true, if_false, if_true, Int.zero_mul, Int.zero_add, Int.add_zero, Int.neg_zero]
  · cases s <;> cases r <;> exact zero_round _
  · rw [pack_self (t := 1074) _ _ _ b1 b2, apply_neg, Int.neg_mul (r.apply n)]
  · exact pack_self _ _ _ a1 a2
  · rw [pack_normalize (j := min i j + 1074) (t := 1074) _ (by omega), Int.sub_mul, aligned, Int.min_comm, Nat.min_comm, aligned, Int.neg_mul, ← Int.sub_eq_add_neg]
    by_cases z : s.apply m * 2 ^ i * 2 ^ 1074 - r.apply n * 2 ^ j * 2 ^ 1074 = 0
    · congr 1; cases s <;> cases r <;> try rfl
      have := Int.mul_pos (Int.mul_pos (show 0 < (m : Int) by omega) (Int.pow_pos (m := i) (show 0 < 2 by decide))) (Int.pow_pos (m := 1074) (show 0 < 2 by decide))
      have := Int.mul_pos (Int.mul_pos (show 0 < (n : Int) by omega) (Int.pow_pos (m := j) (show 0 < 2 by decide))) (Int.pow_pos (m := 1074) (show 0 < 2 by decide))
      simp only [Sign.apply, Int.neg_mul] at z; omega
    · exact round_sign z
theorem mul_eq (h : F64.fmaOk false false a b 0x8000000000000000 = true) : pack binary64 (mul binary64 (double a) (double b)) = F64.fma false false a b 0x8000000000000000 := by
  obtain ⟨⟨x, y, -⟩, e⟩ := fma_finite h
  rw [e, show F64.val 0x8000000000000000 = 0 by decide, show F64.neg 0x8000000000000000 = true by decide]
  obtain ⟨-, -, s, p, ⟨e1, v1⟩ | ⟨m, i, _, e1, a1, a2, v1⟩⟩ := unpacked x <;> obtain ⟨-, -, r, q, ⟨e2, v2⟩ | ⟨n, j, _, e2, b1, b2, v2⟩⟩ := unpacked y <;>
    simp only [double, e1, e2, v1, v2, ← p, ← q, UnpackedFloat.mul, Bool.false_eq_true, if_false, Int.zero_mul, Int.mul_zero, Int.add_zero]
  iterate 3 cases s <;> cases r <;> exact zero_round _
  have k : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have l : (i : Int) - 1074 + ((j : Int) - 1074) ≤ target (m * n) ((i : Int) - 1074 + ((j : Int) - 1074)) := by
    have := (Nat.le_log2 (Nat.ne_of_gt k)).2 (Nat.le_trans a1 (Nat.le_mul_of_pos_right m (show 0 < n by omega))); unfold target; omega
  have := round_units (j := i + j) (t := 1074) (s * r) ((minus s ^^ minus r ^^ false) && (true ^^ false)) k 0 (by simpa using l) (by omega)
  rw [pack_rounded _ k l, show s.apply m * 2 ^ i * (r.apply n * 2 ^ j) = (s * r).apply (m * n * 2 ^ (i + j) : Nat) by
    simp only [Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, apply_scale (s * r) (m * n), apply_mul, Int.pow_add]; ac_rfl, this]
  simp

end SailX86.Fp
