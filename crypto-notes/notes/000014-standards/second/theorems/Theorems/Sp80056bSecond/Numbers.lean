import Standards.Sp80056bSecond
import Standards.Field.Lemmas
import Theorems.Basic
import Theorems.Field
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The symbols, conversions and bounds of SP 800-56B in Mathlib's terms. -/
namespace Standards.Sp80056bSecond.Mathematics

/-! ## 3.2 and B -/

theorem len_eq (x : ℕ) : len x = Nat.log 2 x + 1 := by rw [len, Nat.log2_eq_log_two]

theorem nLen_eq (n : ℕ) : nLen n = ⌈(len n / 8 : ℚ)⌉₊ := by
  have := ceilDiv_eq (len n) 8
  rw [Nat.cast_ofNat] at this
  rw [← this]; unfold nLen len ceilDiv; omega

theorem T_examples : (T 2 [1, 0, 1, 1]).toList = [1, 0] ∧ (T 3 [1, 0, 1, 1]).toList = [1, 0, 1] ∧
    (T 4 [1, 0, 1, 1]).toList = [1, 0, 1, 1] := by decide

theorem toList_T (k : ℕ) (X : Bits) : (T k X).toList = X.take k := by simp [T]

theorem power_eq (x k n : ℕ) : power x k n = x ^ k % n := by
  cases n <;> simp [power, powMod_eq]

theorem inverse_eq_some {x n y : ℕ} : inverse x n = some y ↔ y < n ∧ x * y % n = 1 := by
  have unique {x n y z : ℕ} (hy : y < n ∧ x * y % n = 1) (hz : z < n ∧ x * z % n = 1) : y = z := by
    have : y * (x * z) % n = z * (x * y) % n := by ring_nf
    rwa [Nat.mul_mod, hz.2, Nat.mul_mod z, hy.2, mul_one, mul_one, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hy.1,
      Nat.mod_eq_of_lt hz.1] at this
  have step {x n y : ℕ} (hx : x < n) (hy : y < x ∧ n * y % x = 1) :
      (1 + n * (x - y)) / x < n ∧ x * ((1 + n * (x - y)) / x) % n = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hy.1
    have y0 : y ≠ 0 := by rintro rfl; simp at hy
    have : y + k + 1 ∣ 1 + n * (k + 1) := by
      rw [Nat.dvd_add_iff_right (Dvd.intro _ rfl : y + k + 1 ∣ (y + k + 1) * (n * y / (y + k + 1))), ← add_assoc]
      nth_rw 4 [← hy.2]
      rw [Nat.div_add_mod]
      exact ⟨n, by ring⟩
    rw [show y + k + 1 - y = k + 1 by omega, Nat.mul_div_cancel' this, Nat.add_mul_mod_self_left]
    refine ⟨Nat.div_lt_of_lt_mul ?_, Nat.mod_eq_of_lt (by omega)⟩
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero y0
    nlinarith
  induction n using Nat.strong_induction_on generalizing x y with | _ n ih
  rw [inverse]
  split_ifs with h1 h2
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp [Nat.mod_one]
  · have : 1 < n ∧ x * 1 % n = 1 := ⟨by omega, by simpa⟩
    exact ⟨fun e => Option.some.inj e ▸ this, fun h => congrArg _ (unique this h)⟩
  · have lt : x % n < n := Nat.mod_lt _ (by omega)
    rw [Option.map_eq_some_iff, ← Nat.mod_mul_mod]
    refine ⟨fun ⟨z, hz, e⟩ => e ▸ step lt ((ih _ lt).1 hz), fun h => ?_⟩
    have co : Nat.Coprime n (x % n) := (Nat.coprime_of_mul_modEq_one y (by
      rw [Nat.ModEq, h.2, Nat.mod_eq_of_lt (by omega)])).symm
    have one : 1 < x % n := by
      by_contra h3
      rw [show x % n = 0 by omega] at h; simp at h
    obtain ⟨z, hz, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime co one
    exact ⟨z, (ih _ lt).2 ⟨hz, e⟩, unique (step lt ⟨hz, e⟩) h⟩

/-- `λ(n)` is the exponent of the group of units. -/
theorem lambda_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    lambda p q = Monoid.exponent (ZMod (p * q))ˣ := by
  rw [← ArithmeticFunction.carmichael_eq_exponent (mul_ne_zero hp.ne_zero hq.ne_zero),
    ArithmeticFunction.carmichael_mul ((Nat.coprime_primes hp hq).2 h), ArithmeticFunction.carmichael_of_prime hp,
    ArithmeticFunction.carmichael_of_prime hq, lambda]

theorem BS2I_eq (S : Bytes) : BS2I S = natOfBytesBE S := by
  rw [natOfBytesBE_eq, BS2I, Fin.sum_univ_def]
  congr; ext i; rw [Fin.val_rev]; congr 2; omega

theorem BS2I_eq_ofDigits (S : Bytes) : BS2I S = Nat.ofDigits 256 (S.reverse.map (·.toNat)) := by
  rw [BS2I_eq, natOfBytesBE]
  induction S.reverse <;> simp_all [natOfBytesLE, Nat.ofDigits_cons]

theorem I2BS_eq (n : ℕ) (X : Fin (256 ^ n)) : I2BS n X = bytesBE (.ofNat (8 * n) X) := by
  ext i hi j hj
  have (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; rfl
  simp only [I2BS, bytesBE, bytesLE, Vector.getElem_ofFn, Vector.getElem_reverse, BitVec.getElem_extractLsb',
    BitVec.getLsbD_ofNat, Fin.val_rev]
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofFin, val_mod, ← Int.natCast_mod, Int.toNat_natCast,
    this (n - _), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hj, show 8 * (n - 1 - i) + j < 8 * n by omega, show j + 8 * (n - (i + 1)) = 8 * (n - 1 - i) + j by omega]

theorem BS2I_I2BS (n : ℕ) (X : Fin (256 ^ n)) : BS2I (I2BS n X) = X := by
  rw [BS2I_eq, I2BS_eq, natOfBytesBE_bytesBE, BitVec.toNat_ofNat, pow_mul]; exact Nat.mod_eq_of_lt X.isLt

theorem BS2I_injective {S S' : Bytes} (h : S.length = S'.length) (e : BS2I S = BS2I S') : S = S' :=
  List.reverse_injective (natOfBytesLE_injective (by simpa) (by simpa [BS2I_eq, natOfBytesBE] using e))

theorem I2BS_eq_iff {n : ℕ} {X : Fin (256 ^ n)} {S : Vector Byte n} : I2BS n X = S ↔ X = BS2I S :=
  ⟨fun e => e ▸ (BS2I_I2BS n X).symm, fun e => Vector.toList_inj.1 (BS2I_injective (by simp) (e ▸ BS2I_I2BS n X))⟩

/-! ## 6.2.1 The bounds as printed -/

theorem sq_two_rpow (x : ℝ) : ((2 : ℝ) ^ (x / 2)) ^ 2 = 2 ^ x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring

theorem rpow_lt_iff (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : (2 : ℝ) ^ (x / 2) < y ↔ 2 ^ x < y ^ 2 := by
  rw [← sq_two_rpow x, pow_lt_pow_iff_left₀ (by positivity) hy two_ne_zero]

theorem lt_rpow_iff (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : y < (2 : ℝ) ^ (x / 2) ↔ y ^ 2 < 2 ^ x := by
  rw [← sq_two_rpow x, pow_lt_pow_iff_left₀ hy (by positivity) two_ne_zero]

theorem sized_iff (nBits p : ℕ) :
    Sized nBits p ↔ (2 : ℝ) ^ ((nBits - 1 : ℝ) / 2) < p ∧ p < (2 : ℝ) ^ (nBits / 2 : ℝ) := by
  rw [rpow_lt_iff _ p.cast_nonneg, lt_rpow_iff _ p.cast_nonneg, Real.rpow_sub two_pos, Real.rpow_one,
    Real.rpow_natCast, div_lt_iff₀' two_pos, Sized]
  norm_cast

theorem apart_iff (nBits p q : ℕ) :
    2 ^ nBits < (2 ^ 100 * (p - q : ℤ)) ^ 2 ↔ |(p - q : ℝ)| > (2 : ℝ) ^ (nBits / 2 - 100 : ℝ) := by
  rw [gt_iff_lt, Real.rpow_sub two_pos, div_lt_iff₀' (by positivity), rpow_lt_iff _ (by positivity), mul_pow, mul_pow,
    sq_abs, Real.rpow_natCast, Real.rpow_ofNat]
  norm_cast

theorem large_iff (nBits d : ℕ) : 2 ^ nBits < d ^ 2 ↔ (2 : ℝ) ^ (nBits / 2 : ℝ) < d := by
  rw [rpow_lt_iff _ d.cast_nonneg, Real.rpow_natCast]; norm_cast

/-- For an even length, the bounds in the form of `2^k`. -/
theorem sized_two_mul (k p : ℕ) : Sized (2 * k) p ↔ 2 ^ (2 * k) ≤ 2 * p ^ 2 ∧ p + 1 ≤ 2 ^ k := by
  have : 2 ^ (2 * k) ≠ 2 * p ^ 2 := fun e => by
    have p0 : p ≠ 0 := by rintro rfl; simp at e
    have := congrArg (padicValNat 2) e
    rw [padicValNat.prime_pow, padicValNat.mul two_ne_zero (by positivity), padicValNat_self, padicValNat.pow] at this
    all_goals omega
  rw [Sized, pow_mul' 2 2 k, pow_lt_pow_iff_left₀ p.zero_le (by positivity) two_ne_zero, ← pow_mul']
  omega

/-- 6.4.1.2.1, steps 5a and 5b. -/
theorem sized_iff_step (k p : ℕ) : Sized (2 * k) p ↔
    ¬((p : ℝ) < √2 * 2 ^ ((2 * k : ℕ) / 2 - 1 : ℝ) ∨ (p : ℝ) > 2 ^ ((2 * k : ℕ) / 2 : ℝ) - 1) := by
  have e : ((2 * k : ℕ) / 2 : ℝ) = k := by push_cast; ring
  rw [sized_two_mul, not_or, not_lt, gt_iff_lt, not_lt, e, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_one,
    le_sub_iff_add_le, ← sq_le_sq₀ (a := √2 * _) (by positivity) p.cast_nonneg, mul_pow, Real.sq_sqrt two_pos.le,
    show (2 : ℝ) * (2 ^ k / 2) ^ 2 = 2 ^ (2 * k) / 2 by ring, div_le_iff₀' two_pos]
  norm_cast

/-- 6.4.1.2.1, steps 5d and 5e. -/
theorem gcd_lambda_iff (e p q : ℕ) : e.gcd (lambda p q) = 1 ↔ (p - 1).gcd e = 1 ∧ (q - 1).gcd e = 1 :=
  ⟨fun h => ⟨(Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left ..) h).symm,
      (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right ..) h).symm⟩,
    fun h => Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul ..) (Nat.Coprime.mul_left h.1 h.2).symm⟩

/-- 6.2.1, the remark on item 4a. -/
theorem large_of_le {nBits e d L : ℕ} (he : 1 < e) (h : d * e % L = 1) (hL : e * (2 : ℝ) ^ (nBits / 2 : ℝ) ≤ L) :
    (2 : ℝ) ^ (nBits / 2 : ℝ) < d := by
  have : L < d * e := by
    by_contra! le
    rcases le.eq_or_lt with eq | lt
    · simp [eq] at h
    · rw [Nat.mod_eq_of_lt lt] at h; have := Nat.eq_one_of_mul_eq_one_left h; omega
  have : (L : ℝ) < e * d := by rw [mul_comm]; exact_mod_cast this
  exact lt_of_mul_lt_mul_left (hL.trans_lt this) e.cast_nonneg

/-- 6.3.2.1, step 2. -/
theorem odd_of_length_iff {eBits e : ℕ} (h : 0 < eBits) :
    2 ^ eBits < 2 * e ∧ e < 2 ^ eBits ↔ e ∈ Set.Icc (2 ^ (eBits - 1) + 1) (2 ^ eBits - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have := Nat.two_pow_pos k
  simp [pow_succ]; omega

end Standards.Sp80056bSecond.Mathematics
