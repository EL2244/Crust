import Isa.Word
/-! # Rounding of doubles: F64.round is that of Lean's model of IEEE 754 -/
namespace SailX86.Fp
open Isa Float.Model Float.Model.UnpackedFloat Format
set_option exponentiation.threshold 3000

def minus : Sign → Bool | .negative => true | .positive => false

theorem shifted (n k : Nat) : let x := (⟨n, false, false⟩ : ExtendedMantissa) >>> k
    x.mantissa = n / 2 ^ k ∧ (x.roundBit = true ↔ 2 ^ k ≤ 2 * (n % 2 ^ k)) ∧ (x.stickyBit = true ↔ n % 2 ^ k ≠ 0 ∧ 2 * (n % 2 ^ k) ≠ 2 ^ k) := by
  induction k with
  | zero => simp [HShiftRight.hShiftRight, Nat.repeat, Nat.mod_one]
  | succ k ih =>
    obtain ⟨a, b, c⟩ := ih
    have := Nat.mod_lt n (Nat.two_pow_pos k)
    show (ExtendedMantissa.shiftRightOne ((⟨n, false, false⟩ : ExtendedMantissa) >>> k)).mantissa = _ ∧ ((ExtendedMantissa.shiftRightOne ((⟨n, false, false⟩ : ExtendedMantissa) >>> k)).roundBit = true ↔ _) ∧
      ((ExtendedMantissa.shiftRightOne ((⟨n, false, false⟩ : ExtendedMantissa) >>> k)).stickyBit = true ↔ _)
    simp only [ExtendedMantissa.shiftRightOne, a, Bool.or_eq_true, b, c, bne_iff_ne, Nat.mod_pow_succ]
    simp only [Nat.pow_succ, Nat.div_div_eq_div_mul, true_and]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with e | e <;> simp only [e] <;> omega
theorem rounded (n k : Nat) : ((⟨n, false, false⟩ : ExtendedMantissa) >>> k).roundedMantissa = F64.rne n k := by
  obtain ⟨a, b, c⟩ := shifted n k
  generalize (⟨n, false, false⟩ : ExtendedMantissa) >>> k = x at *
  obtain ⟨m, r, s⟩ := x
  have := Nat.two_pow_pos k
  simp only [F64.rne, Nat.shiftRight_eq_div_pow, ← a] at *
  cases r <;> cases s <;> simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven, Bool.false_eq_true, false_iff, true_iff] at * <;> split <;> omega
theorem rne_scale (n k j : Nat) : F64.rne (n * 2 ^ j) (k + j) = F64.rne n k := by
  have p := Nat.two_pow_pos j
  simp only [F64.rne, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_div_mul_right _ _ p, Nat.mul_mod_mul_right, ← Nat.mul_assoc, Nat.mul_lt_mul_right p, Nat.mul_left_inj (Nat.ne_of_gt p)]
theorem rne_zero (n : Nat) : F64.rne n 0 = n := by simp [F64.rne, Nat.mod_one]
theorem log2_scale (h : 0 < n) (j : Nat) : (n * 2 ^ j).log2 = n.log2 + j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm, Nat.log2_two_mul (Nat.ne_of_gt (Nat.mul_pos h (Nat.two_pow_pos j))), ih]; rfl
def target (n : Nat) (e : Int) : Int := max (n.log2 + e - 52) (-1074)
theorem target_eq : binary64.targetExponent (totalExponent n e) = target n e := by
  simp only [targetExponent, totalExponent, target, mantissaBits, minExponent]; omega
theorem target_scale (h : 0 < n) (j : Nat) : target (n * 2 ^ j) (e - j) = target n e := by simp only [target, log2_scale h]; omega
/-- A mantissa at its exponent has 53 bits, or fewer at the least exponent. -/
theorem quotient (h : 0 < n) (k : Nat) (l : n.log2 ≤ 52 + k) : n / 2 ^ k < 2 ^ 53 ∧ (n.log2 = 52 + k → 2 ^ 52 ≤ n / 2 ^ k) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.le_div_iff_mul_le (Nat.two_pow_pos k), ← Nat.pow_add, ← Nat.pow_add]
  exact ⟨Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega)), fun e => e ▸ Nat.log2_self_le (Nat.ne_of_gt h)⟩
theorem components (s : Sign) (e m : Nat) (he : e < 2048) : packComponents binary64 s (.ofNat _ e) (.ofNat _ m) = F64.signed (minus s) (e * 2 ^ 52 + m % 2 ^ 52) := by
  have := Nat.mod_lt m (Nat.two_pow_pos 52)
  refine BitVec.eq_of_toNat_eq (n := 64) (Eq.symm ?_)
  show (F64.signed ..).toNat = (packComponents binary64 s (.ofNat _ e) (.ofNat _ m)).toNat
  have v (x) : (BitVec.ofNat 64 x).toNat = x % 2 ^ 64 := rfl
  cases s <;> simp only [F64.signed, v] <;> simp only [packComponents, minus, Sign.toBitVec, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he] <;>
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 11) he, ← Nat.shiftLeft_add_eq_or_of_lt this] <;> simp only [Nat.shiftLeft_eq, if_true, Bool.false_eq_true, if_false] <;> omega
theorem pack_finite {m : Nat} {e : Int} (s : Sign) (h : 0 < m) (a : m < 2 ^ 53) (b : -1074 ≤ e) (c : 2 ^ 52 ≤ m ∨ e = -1074) :
    pack binary64 (.finite s m e h) = F64.signed (minus s) (min ((e + 1074).toNat * 2 ^ 52 + m) (2047 * 2 ^ 52)) := by
  have l : m.log2 + 1 = 53 ↔ 2 ^ 52 ≤ m := by
    have := (Nat.log2_lt (Nat.ne_of_gt h)).2 a
    rw [← Nat.le_log2 (Nat.ne_of_gt h)]; omega
  simp only [UnpackedFloat.pack, exponentBias, mantissaBits, Nat.reduceAdd, l]
  split
  · rw [Nat.min_eq_right (by omega)]; exact components s 2047 0 (by decide)
  split
  · rw [components _ _ _ (by omega)]; congr 1; omega
  · rw [show 0#11 = .ofNat 11 0 from rfl, components _ _ _ (by omega)]; congr 1; omega
def number (s : Sign) (m : Nat) (e : Int) : UnpackedFloat := if h : m = 0 then .zero s else .finite s m e (Nat.pos_of_ne_zero h)
theorem pack_rounded {n : Nat} {e : Int} (s : Sign) (h : 0 < n) (le : e ≤ target n e) :
    pack binary64 (roundWithAccuracy binary64 s n e .exact) = F64.signed (minus s) (min ((target n e + 1074).toNat * 2 ^ 52 + F64.rne n (target n e - e).toNat) (2047 * 2 ^ 52)) := by
  have x : ∀ m, ExtendedMantissa.ofMantissaAndAccuracy m .exact = ⟨m, false, false⟩ := fun _ => rfl
  show pack binary64 (number s _ _) = _
  simp only [shiftToTargetExponent, shiftToExponent, x, target_eq, rounded, (shifted ..).1]
  have q := quotient h (target n e - e).toNat (by unfold target; omega)
  have r : n / 2 ^ (target n e - e).toNat ≤ F64.rne n (target n e - e).toNat ∧ F64.rne n (target n e - e).toNat ≤ n / 2 ^ (target n e - e).toNat + 1 := by
    simp only [F64.rne, Nat.shiftRight_eq_div_pow]; split <;> omega
  have t : -1074 ≤ target n e ∧ (2 ^ 52 ≤ n / 2 ^ (target n e - e).toNat ∨ target n e = -1074) := by
    refine ⟨by unfold target; omega, ?_⟩
    by_cases c : n.log2 = 52 + (target n e - e).toNat
    · exact .inl (q.2 c)
    · right; unfold target at *; omega
  rw [show e + (target n e - e).toNat = target n e by omega]
  generalize F64.rne n (target n e - e).toNat = m at *
  generalize n / 2 ^ (target n e - e).toNat = d at *
  generalize target n e = E at *
  by_cases c : m = 2 ^ 53
  · have : (target m E - E).toNat = 1 := by rw [target, c, Nat.log2_two_pow]; omega
    simp only [this]
    rw [number, dif_neg (by omega), pack_finite _ _ (by omega) (by omega) (by omega), show (E + (1 : Nat) + 1074).toNat * 2 ^ 52 + m / 2 ^ 1 = (E + 1074).toNat * 2 ^ 52 + m by omega]
  · have : (target m E - E).toNat = 0 := by
      have : m.log2 < 53 := by
        by_cases z : m = 0
        · subst z; decide
        · exact (Nat.log2_lt z).2 (by omega)
      unfold target; omega
    simp only [this, Nat.pow_zero, Nat.div_one, Int.natCast_zero, Int.add_zero, number]
    split
    · obtain rfl : E = -1074 := by omega
      subst m; exact components s 0 0 (by decide)
    · exact pack_finite _ _ (by omega) t.1 (by omega)
/-- In units of 2^-(1074 + t) -/
theorem round_units {n j t : Nat} {e : Int} (s : Sign) (z) (h : 0 < n) (k : Nat) (le : e - k ≤ target n e) (hj : j = e + 1074 + t) :
    F64.round z (s.apply (n * 2 ^ j : Nat)) t = F64.signed (minus s) (min ((target n e + 1074).toNat * 2 ^ 52 + F64.rne (n * 2 ^ k) (target n e - (e - k)).toNat) (2047 * 2 ^ 52)) := by
  have p : 0 < n * 2 ^ j := Nat.mul_pos h (Nat.two_pow_pos j)
  have a : (s.apply (n * 2 ^ j : Nat)).natAbs = n * 2 ^ j ∧ s.apply (n * 2 ^ j : Nat) ≠ 0 ∧ decide (s.apply (n * 2 ^ j : Nat) < 0) = minus s := by
    generalize n * 2 ^ j = N at *; cases s <;> simp only [Sign.apply, minus] <;> exact ⟨by omega, by omega, by first | exact decide_eq_true (show -(N : Int) < 0 by omega) | exact decide_eq_false (show ¬ (N : Int) < 0 by omega)⟩
  simp only [F64.round, a, if_false, log2_scale h]
  have b : max (n.log2 + j + 1 - 53) t = t + (target n e + 1074).toNat := by unfold target; omega
  rw [b, Nat.add_sub_cancel_left, ← rne_scale (n * 2 ^ j) _ k, ← rne_scale (n * 2 ^ k) _ j, Nat.mul_right_comm]
  congr 4; unfold target at *; omega
theorem pack_round {n j t : Nat} {e : Int} (s : Sign) (z) (h : 0 < n) (hj : j = e + 1074 + t) : pack binary64 (round binary64 s n e) = F64.round z (s.apply (n * 2 ^ j : Nat)) t := by
  simp only [round, decreaseExponent, target_eq, Nat.shiftLeft_eq]
  rw [pack_rounded s (Nat.mul_pos h (Nat.two_pow_pos _)) (by rw [target_scale h]; omega), target_scale h, round_units s z h (e - target n e).toNat (by omega) hj]
theorem pack_normalize {v e : Int} {j t : Nat} (z : Sign) (hj : j = e + 1074 + t) : pack binary64 (normalize binary64 v e z) = F64.round (minus z) (v * 2 ^ j) t := by
  unfold normalize
  split <;> rename_i c
  · have c := Int.compare_eq_lt.1 c
    rw [pack_round _ (minus z) (by omega) hj]; congr 1; simp [Sign.apply, Int.toNat_of_nonneg (show 0 ≤ -v by omega), Int.neg_mul]
  · obtain rfl := Int.compare_eq_eq.1 c
    simp only [Int.zero_mul, F64.round, if_true]; exact components z 0 0 (by decide)
  · have c := Int.compare_eq_gt.1 c
    rw [pack_round _ (minus z) (by omega) hj]; congr 1; simp [Sign.apply, Int.toNat_of_nonneg (show 0 ≤ v by omega)]

/-- A double that is zero or normal, unpacked -/
theorem unpacked {a : W} (h : F64.plain a = true) : F64.isNaN a = false ∧ F64.isInf a = false ∧ ∃ s, minus s = F64.neg a ∧ (unpack binary64 a = .zero s ∧ F64.val a = 0 ∨
    ∃ (m j : Nat) (p : 0 < m), unpack binary64 a = .finite s m (j - 1074) p ∧ 2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ F64.val a = s.apply m * 2 ^ j) := by
  have e : (unpackExponent (spec := binary64) a).toNat = F64.expo a := rfl
  have f : (unpackMantissa (spec := binary64) a).toNat = F64.frac a := by simp [unpackMantissa, F64.frac]
  have s : minus (.ofBitVec (unpackSign (spec := binary64) a)) = F64.neg a := by
    simp only [Sign.ofBitVec, unpackSign, F64.neg, ← BitVec.toNat_inj, BitVec.extractLsb'_toNat, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    split <;> simp [minus] at * <;> omega
  have fl : F64.frac a < 2 ^ 52 := Nat.mod_lt _ (by decide)
  simp only [F64.plain, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  refine ⟨by simp [F64.isNaN, h.1], by simp [F64.isInf, h.1], _, s, ?_⟩
  simp only [UnpackedFloat.unpack, F64.val, F64.mag, ← s]
  rw [if_neg fun q => h.1 (by rw [← e, q]; rfl)]
  by_cases z : F64.expo a = 0
  · have y := h.2.resolve_left (· z)
    exact .inl ⟨by rw [if_pos (BitVec.eq_of_toNat_eq (y := 0#11) (e.trans z)), dif_pos (BitVec.eq_of_toNat_eq (y := 0#52) (f.trans y))], by simp [z, y]⟩
  · have m : (1#1 ++ unpackMantissa (spec := binary64) a).toNat = 2 ^ 52 + F64.frac a := by
      rw [BitVec.toNat_append, f, ← Nat.shiftLeft_add_eq_or_of_lt fl]; rfl
    refine .inr ⟨2 ^ 52 + F64.frac a, F64.expo a - 1, by omega, ?_, by omega, by omega, ?_⟩
    · rw [if_neg fun q => z (by rw [← e, q]; rfl)]; congr 1; simp only [exponentBias, e]; omega
    · rw [if_neg z, Nat.shiftLeft_eq]; cases Sign.ofBitVec (unpackSign (spec := binary64) a) <;> simp [minus, Sign.apply, Int.neg_mul]
/-- Such a number is its own rounding. -/
theorem pack_self {m j t : Nat} (s : Sign) (z) (p : 0 < m) (a : 2 ^ 52 ≤ m) (b : m < 2 ^ 53) : pack binary64 (.finite s m (j - 1074) p) = F64.round z (s.apply m * 2 ^ j * 2 ^ t) t := by
  have l : m.log2 = 52 := by have := (Nat.log2_lt (Nat.ne_of_gt p)).2 b; have := (Nat.le_log2 (Nat.ne_of_gt p)).2 a; omega
  have e : target m (j - 1074) = j - 1074 := by unfold target; omega
  have := round_units (e := j - 1074) (j := j + t) (t := t) s z p 0 (by omega) (by omega)
  rw [pack_finite s p b (by omega) (.inl a), show s.apply m * 2 ^ j * 2 ^ t = s.apply (m * 2 ^ (j + t) : Nat) by cases s <;> simp [Sign.apply, Int.pow_add, Int.mul_assoc, Int.neg_mul], this, e]
  simp [rne_zero]

end SailX86.Fp
