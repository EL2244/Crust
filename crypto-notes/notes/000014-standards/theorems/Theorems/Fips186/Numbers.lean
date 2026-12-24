import Standards.Basic.Lsb
import Standards.Fips186
import Theorems.Field
import Theorems.Rfc6979.Conversions
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! FIPS 186-5, 2.1, 2.3 and B.1, B.2, B.4, B.5, B.7, B.8: hash functions, lengths, inverses, conversions,
squares and sieves. -/
namespace Standards.Fips186
open Rfc8017 (Positive)

/-! ## 2.1 Hash functions -/

namespace HashFunction

/-- 2.1: bit `k` changes places within its group of 8 bits, or of fewer in the last group. -/
theorem getElem_reverseOctets (X : Bits) (k : ℕ) (h : k < X.length) :
    (reverseOctets X)[k] = X[8 * (k / 8) + (min 8 (X.length - 8 * (k / 8)) - 1 - k % 8)]'(by omega) := by
  simp [reverseOctets, Vector.getElem_append, Vector.getElem_flatten]
  split <;> congr 1 <;> omega

/-- 2.1: the change undoes itself. -/
theorem reverseOctets_reverseOctets (X : Bits) : (reverseOctets (reverseOctets X)).toList = X := by
  refine List.ext_getElem (by simp) fun k _ h => ?_
  simp only [Vector.getElem_toList, getElem_reverseOctets, Vector.length_toList]
  congr 1; omega

/-- 2.1: on whole octets, the change between the two orders of bits. -/
theorem reverseOctets_bitsOfBytesMsb (M : Bytes) : (reverseOctets (bitsOfBytesMsb M)).toList = bitsOfBytesLsb M := by
  refine List.ext_getElem (by simp) fun k _ h => ?_
  simp only [Vector.getElem_toList, getElem_reverseOctets, getElem_bitsOfBytesLsb, getElem_bitsOfBytesMsb,
    length_bitsOfBytesMsb]
  rw [length_bitsOfBytesLsb] at h
  have (j) (e : j = 8 * (k / 8) + (min 8 (8 * M.length - 8 * (k / 8)) - 1 - k % 8)) :
    j / 8 = k / 8 ∧ 7 - j % 8 = k % 8 := by omega
  simp only [this _ rfl]

/-- 2.1: on octet strings, the function of FIPS 202 with its own order of bits. -/
theorem bytes_ofFips202 (B L f sizes) :
    (ofFips202 B L f sizes).bytes = .ofBitsLsb B L (2 ^ B / 8) (fun M _ => f M) sizes := by
  refine congrArg (Hash.mk B L _ · sizes) (funext₂ fun M _ => Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_))
  rw [bitsOfBytesMsb_bytesOfBitsMsb]
  change (reverseOctets (f (reverseOctets (bitsOfBytesMsb M)))).toList = bitsOfBytesMsb (bytesOfBitsLsb (f _))
  rw [reverseOctets_bitsOfBytesMsb, ← bitsOfBytesLsb_bytesOfBitsLsb (f _),
    ← reverseOctets_bitsOfBytesMsb (bytesOfBitsLsb _), reverseOctets_reverseOctets]

end HashFunction

/-- 2.3: on octet strings, the functions of FIPS 180-4. -/
theorem SHA1_bytes : SHA1.bytes = Fips180.SHA1.bytes := rfl
theorem SHA2_bytes : SHA224.bytes = Fips180.SHA224.bytes ∧ SHA256.bytes = Fips180.SHA256.bytes ∧
    SHA384.bytes = Fips180.SHA384.bytes ∧ SHA512.bytes = Fips180.SHA512.bytes ∧
    SHA512_224.bytes = Fips180.SHA512_224.bytes ∧ SHA512_256.bytes = Fips180.SHA512_256.bytes :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2.3 Lengths -/

/-- 2.3: `len a` is the `L` with `2^(L-1) ≤ a < 2^L`. -/
theorem len_eq_succ {a n : ℕ} : len a = n + 1 ↔ 2 ^ n ≤ a ∧ a < 2 ^ (n + 1) := by
  have := Nat.two_pow_pos n
  unfold len; split
  · omega
  · rw [Nat.add_right_cancel_iff, Nat.log2_eq_iff ‹_›]

/-- 2.3: no `L ≥ 1` fits `a = 0`, whose length is 0 by B.2.1. -/
theorem len_eq_zero {a : ℕ} : len a = 0 ↔ a = 0 := by unfold len; split <;> omega

/-- B.2.1, B.2.2: the binary length of `C` is the smallest `n` with `C < 2^n`. -/
theorem len_least (C : ℕ) : IsLeast {n | C < 2 ^ n} (len C) := Rfc6979.qlen_least C

/-- 2.3. -/
theorem ceilLog2_eq (a : ℕ) : ceilLog2 a = Nat.clog 2 a ∧ ceilLog2 a = ⌈Real.logb 2 a⌉₊ := by
  have : ceilLog2 a = Nat.clog 2 a := le_antisymm
    ((len_least _).2 (by have := Nat.le_pow_clog one_lt_two a; have := Nat.two_pow_pos (Nat.clog 2 a); simp; omega))
    ((Nat.clog_le_iff_le_pow one_lt_two).2 (by have := lt_two_pow_len (a - 1); unfold ceilLog2; omega))
  exact ⟨this, by rw [this]; exact_mod_cast (Real.natCeil_logb_natCast 2 a).symm⟩

/-- 2.3: `⌈log₂ a⌉` is `len a`, except at the powers of two. -/
theorem ceilLog2_eq_len {a : ℕ} : ceilLog2 a = len a ↔ ¬∃ k, a = 2 ^ k := by
  rcases e : len a with _ | n
  · simp [len_eq_zero.1 e, ceilLog2, len]; intro k; positivity
  · obtain ⟨h1, h2⟩ := len_eq_succ.1 e
    rw [ceilLog2, len_eq_succ]
    have := Nat.two_pow_pos n
    refine ⟨?_, fun h => ⟨?_, by omega⟩⟩
    · rintro ⟨h3, -⟩ ⟨k, rfl⟩
      have := (Nat.pow_lt_pow_iff_right one_lt_two).1 h2
      have := (Nat.pow_lt_pow_iff_right one_lt_two).1 (show 2 ^ n < 2 ^ k by omega)
      omega
    · have : a ≠ 2 ^ n := fun e => h ⟨n, e⟩
      omega

/-- 2.3: the two values at a power of two. -/
theorem ceilLog2_two_pow (k : ℕ) : ceilLog2 (2 ^ k) = k ∧ len (2 ^ k) = k + 1 :=
  ⟨by rw [(ceilLog2_eq _).1, Nat.clog_pow _ _ one_lt_two],
    len_eq_succ.2 ⟨le_rfl, by rw [pow_succ]; have := Nat.two_pow_pos k; omega⟩⟩

/-! ## B.1 Inverses -/

private theorem repeat_spec (z a : ℤ) (i j : ℕ) (y₂ y₁ : ℤ) (h) (hi : a ∣ y₂ * z - i) (hj : a ∣ y₁ * z - j) :
    (inverse.repeat i j y₂ y₁ h).1 = i.gcd j ∧ a ∣ (inverse.repeat i j y₂ y₁ h).2 * z - i.gcd j := by
  fun_induction inverse.repeat i j y₂ y₁ h with
  | case1 i j y₂ y₁ _ q r y _ ih =>
    have e : r = i % j := (Nat.mod_def ..).symm
    have : i.gcd j = j.gcd r := by rw [e, Nat.gcd_comm i, Nat.gcd_rec, Nat.gcd_comm]
    rw [this]
    refine ih hj ?_
    have : (r : ℤ) = i - j * q := by simp only [r]; rw [Nat.cast_sub (Nat.mul_div_le ..)]; simp [q]
    rw [this, show y * z - (i - j * q) = (y₂ * z - i) - (y₁ * z - j) * q by simp only [y]; ring]
    exact dvd_sub hi (hj.mul_right _)
  | case2 i j y₂ y₁ _ q r _ =>
    have e : r = i % j := (Nat.mod_def ..).symm
    rw [Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero (by omega))]
    exact ⟨rfl, hj⟩

private theorem inverse_spec {z a : ℕ} (h0 : 0 < z) (h : z < a) :
    if z.gcd a = 1 then ∃ x < a, inverse z a = some x ∧ z * x % a = 1 else inverse z a = none := by
  obtain ⟨e, d⟩ := repeat_spec z a a z 0 1 h0 (by simp) (by simp)
  rw [inverse, dif_no (by omega)]
  dsimp only
  rw [e, Nat.gcd_comm a]
  split
  next g =>
    have : NeZero a := ⟨by omega⟩
    refine ⟨_, Fin.isLt _, if_no (not_not.2 g) _ _, ?_⟩
    rw [Nat.gcd_comm, g] at d
    zify; rw [coe_mod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm,
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd d)]
    exact Int.emod_eq_of_lt (by simp) (by omega)
  next => rfl

/-- B.1: ERROR, unless `0 < z < a` and `GCD(z, a) = 1`. -/
theorem inverse_eq_none {z a : ℕ} : inverse z a = none ↔ ¬(0 < z ∧ z < a ∧ z.gcd a = 1) := by
  by_cases h : 0 < z ∧ z < a
  · have := inverse_spec h.1 h.2
    split at this
    · obtain ⟨x, -, e, -⟩ := this; simp_all
    · simp_all
  · rw [inverse, dif_yes (by omega)]; simp; omega

/-- B.1: the result is the inverse of `z` modulo `a` below `a`. -/
theorem inverse_eq_some {z a x : ℕ} : inverse z a = some x ↔ 0 < z ∧ z < a ∧ x < a ∧ z * x % a = 1 := by
  by_cases h : 0 < z ∧ z < a
  · have := inverse_spec h.1 h.2
    have one : 1 % a = 1 := Nat.mod_eq_of_lt (by omega)
    split at this
    next g =>
      obtain ⟨y, lt, e, hy⟩ := this
      rw [e, Option.some_inj]
      refine ⟨by rintro rfl; exact ⟨h.1, h.2, lt, hy⟩, fun ⟨_, _, hx, e⟩ => ?_⟩
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime (Nat.gcd_comm .. ▸ g) (hy.trans e.symm)) lt hx
    next g =>
      refine iff_of_false (by simp [this]) fun ⟨_, _, _, e⟩ => g ?_
      exact Nat.coprime_of_mul_modEq_one x (e.trans one.symm)
  · rw [inverse, dif_yes (by omega)]; simp; omega

/-- B.1: the range `0 < z⁻¹ < a`. -/
theorem inverse_range {z a x : ℕ} (h : inverse z a = some x) : 0 < x ∧ x < a := by
  obtain ⟨-, -, lt, e⟩ := inverse_eq_some.1 h
  exact ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at e), lt⟩

/-! ## B.2 Conversions -/

/-- B.2.1. -/
theorem bitStringToInteger_eq (b : Bits) :
    bitStringToInteger b = ∑ i : Fin b.length, 2 ^ (b.length - (i + 1)) * b[i].toNat := by
  rw [bitStringToInteger, natOfBitsMsb_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Nat.sub_sub, add_comm 1]

/-- B.2.1, B.2.2: the range `0 ≤ x < 2^n`. -/
theorem bitStringToInteger_lt (b : Bits) : bitStringToInteger b < 2 ^ b.length := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [bitStringToInteger, natOfBitsMsb, testBit_natOfBitsLsb, List.getElem?_eq_none (by simpa)]; rfl

/-- B.2.2: the result is the one string of `n` bits whose value by B.2.1 is `C`. -/
theorem integerToBitString_eq_iff {n C : ℕ} (h) (b : Vector Bool n) :
    integerToBitString n C h = b ↔ bitStringToInteger b = C := by
  refine ⟨by rintro rfl; exact natOfBitsMsb_bitsMsb _, ?_⟩
  rintro rfl
  exact (congrArg bitsMsb (BitVec.eq_of_toNat_eq (by exact (Nat.mod_eq_of_lt h).symm))).trans (bitsMsb_natOfBitsMsb b)

/-- B.2.3: the result is the one string of `L` octets `C_{L-1}, …, C_0` with `C = ∑ C_i 256^i`. -/
theorem integerToOctetString_eq_iff {C L : ℕ} (h) (X : Vector Byte L) :
    integerToOctetString C L h = X ↔ ∑ i : Fin L, X[L - 1 - i].toNat * 256 ^ i.val = C := by
  have value (X : Vector Byte L) : natOfBytesBE X = ∑ i : Fin L, X[L - 1 - i].toNat * 256 ^ i.val := by
    rw [natOfBytesBE, natOfBytesLE_eq]
    exact Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => by simp
  rw [← value]
  refine ⟨by rintro rfl; exact natOfBytesBE_bytesBE _, fun e => ?_⟩
  refine Vector.toList_inj.1 (List.reverse_injective (natOfBytesLE_injective (by simp) ?_))
  exact (natOfBytesBE_bytesBE _).trans e.symm

/-- B.2.1, B.2.2: the conversions F.4 and F.3 of SP 800-186. -/
theorem bitString_eq_Sp800186 :
    bitStringToInteger = Sp800186.bitStringToInteger ∧ @integerToBitString = @Sp800186.integerToBitString := ⟨rfl, rfl⟩

/-- B.2.3: I2OSP of RFC 8017, which OS2IP undoes. -/
theorem integerToOctetString_eq_I2OSP {C L : ℕ} (h) : Rfc8017.I2OSP C L = some (integerToOctetString C L h) ∧
    Rfc8017.OS2IP (integerToOctetString C L h) = C :=
  ⟨dif_no (by omega) .., natOfBytesBE_bytesBE _⟩

/-- B.2.3: `int2octets` of RFC 6979, for the length `L` of B.2.4. -/
theorem integerToOctetString_eq_int2octets {N x : ℕ} (h : x < N) :
    integerToOctetString x (octetLength N) (lt_pow_octetLength h.le) = Rfc6979.int2octets N x := rfl

/-- B.2.1: `bits2int` of RFC 6979 is B.2.1 on the `len(N)` leftmost bits. -/
theorem bits2int_eq (N : ℕ) (b : Bits) : Rfc6979.bits2int N b = bitStringToInteger (b.take (len N)) :=
  Rfc6979.bits2int_eq_take N b

/-- B.2.4: `L` is the least length for which step 4 takes every `C ≤ N`. -/
theorem octetLength_least (N : ℕ) : IsLeast {L | N < 256 ^ L} (octetLength N) :=
  ⟨lt_pow_octetLength le_rfl, fun L h =>
    ceilDiv_le ((len_least N).2 (by change N < 2 ^ (L * 8); rwa [mul_comm, pow_mul]))⟩

/-- B.2.4: the value of the result, where `C` is the value of the `len(N)` leftmost bits. -/
theorem value_bitStringToOctetString (b : Bits) (N : ℕ) [NeZero N] {C : ℕ}
    (hC : C = bitStringToInteger (b.take (len N))) :
    natOfBytesBE (bitStringToOctetString b N) = if C = N then N else C % N := by
  have e : bitStringToInteger (if h : b.length < len N
      then (zeros (len N - b.length) ++ first b.length b).cast (by omega)
      else first (len N) b : Vector Bool (len N)) = C := by
    rw [hC, ← bits2int_eq, Rfc6979.bits2int]
    rcases lt_trichotomy b.length (len N) with h | h | h
    · rw [dif_yes h, dif_no (show ¬Rfc6979.qlen N < _ from h.not_gt)]; rfl
    · rw [dif_no h.not_lt, dif_no (show ¬Rfc6979.qlen N < _ from h.not_gt)]
      simp [bitStringToInteger, Vector.toList_cast, Vector.toList_append,
        show Rfc6979.qlen N = b.length from h.symm, ← h]
    · rw [dif_no h.not_gt, dif_yes (show Rfc6979.qlen N < _ from h)]; rfl
  simp only [bitStringToOctetString, integerToOctetString, natOfBytesBE_bytesBE, e, BitVec.toNat_ofNatLT]
  by_cases h : C > N
  · rw [dif_yes h, if_no (by omega)]; simp; norm_cast
  · rw [dif_no h]; split
    · assumption
    · exact (Nat.mod_eq_of_lt (show C < N by omega)).symm

/-- B.2.4: `bits2octets` of RFC 6979, except when the `len(N)` leftmost bits have the value `N`, which step 3
does not reduce. -/
theorem bitStringToOctetString_eq_iff (b : Bits) (N : ℕ) [NeZero N] :
    bitStringToOctetString b N = Rfc6979.bits2octets N b ↔ bitStringToInteger (b.take (len N)) ≠ N := by
  have v := value_bitStringToOctetString b N rfl
  have v' : natOfBytesBE (Rfc6979.bits2octets N b) = bitStringToInteger (b.take (len N)) % N := by
    rw [Rfc6979.bits2octets_eq, ← natOfBitsMsb_bitsOfBytesMsb, Rfc6979.value_int2octets, bits2int_eq]
  constructor
  · intro e h
    rw [e, if_yes h] at v
    have := Nat.mod_lt (bitStringToInteger (b.take (len N))) (NeZero.pos N)
    exact (v.symm.trans v').not_gt this
  · intro h
    refine Vector.toList_inj.1 (List.reverse_injective
      (natOfBytesLE_injective (by simp; exact Vector.length_toList.symm) ?_))
    exact (v.trans (if_no h ..)).trans v'.symm

/-- B.2.4: the bits of `N = 5` give 5, where `bits2octets` gives 0. -/
theorem bitStringToOctetString_example :
    (bitStringToOctetString [1, 0, 1] 5).toList = [5] ∧ (Rfc6979.bits2octets 5 [1, 0, 1]).toList = [0] := by
  decide +kernel

/-! ## B.4 Perfect squares -/

section
open perfectSquare
variable {C : ℕ} {X : ℚ}

private theorem next_sub (hX : 0 < X) : (next C X : ℝ) - √C = (X - √C) ^ 2 / (2 * X) := by
  have : (X : ℝ) ≠ 0 := by positivity
  have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) C)
  simp only [next]; push_cast; field_simp; linarith

private theorem next_pos (hX : 0 < X) : 0 < next C X := by unfold next; positivity

private theorem sqrt_le_next (hX : 0 < X) : √C ≤ next C X := by
  have := next_sub (C := C) hX
  have : (0 : ℝ) ≤ (X - √C) ^ 2 / (2 * X) := by positivity
  linarith

private theorem sqrt_bounds (hC : 0 < C) : 2 ^ m C ≤ 2 * √C ∧ √C < 2 ^ m C := by
  obtain ⟨n, e⟩ : ∃ n, len C = n + 1 := Nat.exists_eq_succ_of_ne_zero (mt len_eq_zero.1 hC.ne')
  obtain ⟨h1, h2⟩ := len_eq_succ.1 e
  have hm : m C = n / 2 + 1 := by simp only [m, e, ceilDiv]; omega
  have h3 : (2 ^ (n / 2)) ^ 2 ≤ C := le_trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)) h1
  have h4 : C < (2 ^ (n / 2 + 1)) ^ 2 := h2.trans_le (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
  rw [hm, pow_succ', mul_le_mul_iff_right₀ two_pos, ← pow_succ', Real.le_sqrt' (by positivity),
    Real.sqrt_lt' (by positivity)]
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- B.4, note 1: the inequality holds from `X > √C / 2` on, and step 5 keeps it. -/
theorem perfectSquare.note1 (hC : 0 < C) (h : √C / 2 < X) :
    |X - √C| < X ∧ √C / 2 < next C X := by
  have : 0 < √C := by positivity
  have hX : 0 < X := by exact_mod_cast (show (0 : ℝ) < X by linarith)
  have := sqrt_le_next (C := C) hX
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- B.4, note 1: every `X₀` of step 4 is above `√C / 2`. -/
theorem perfectSquare.start (hC : 0 < C) {X₀ : ℕ} (h : 2 * X₀ ≥ 2 ^ m C) : √C / 2 < X₀ := by
  have := (sqrt_bounds hC).2
  have : (2 : ℝ) ^ m C ≤ 2 * X₀ := by exact_mod_cast h
  linarith

/-- B.4, note 2, with `i + 1` for the text's `i ≥ 1`. -/
theorem perfectSquare.note2 (hC : 0 < C) {X₀ : ℚ} (h : √C / 2 < X₀) (i : ℕ) (X : ℕ → ℚ) (hX : X = ((next C)^[·] X₀)) :
    0 ≤ X (i + 1) - √C ∧ X (i + 1) - √C = (X i - √C) ^ 2 / (2 * X i) ∧ X (i + 1) - √C < X₀ / 2 ^ (i + 1) := by
  have hs : 0 < √C := by positivity
  have step (i) : X (i + 1) = next C (X i) := by simp [hX, Function.iterate_succ_apply']
  have half (i) : √C / 2 < X i := by
    induction i with
    | zero => simpa [hX]
    | succ i ih => exact step i ▸ (note1 hC ih).2
  have pos (i) : (0 : ℝ) < X i := by linarith [half i]
  have eq (i) := step i ▸ next_sub (C := C) (X := X i) (by exact_mod_cast pos i)
  have bound (i) : |X i - √C| < X₀ / 2 ^ i := by
    induction i with
    | zero => simpa [hX] using (note1 hC h).1
    | succ i ih =>
      have := (note1 hC (half i)).1
      rw [eq, abs_of_nonneg (by have := pos i; positivity), div_lt_iff₀ (by linarith [pos i]),
        ← sq_abs, pow_succ, pow_succ 2]
      have := abs_nonneg (X i - √C)
      have : (X₀ : ℝ) / (2 ^ i * 2) * (2 * X i) = X₀ / 2 ^ i * X i := by field_simp
      rw [this, pow_one]; exact mul_lt_mul'' ih ‹_› ‹_› ‹_›
  exact ⟨by rw [eq]; have := pos i; positivity, eq i, (le_abs_self _).trans_lt (bound _)⟩

/-- B.4, note 2: `m` steps from an `X₀` of step 4 come within 1 of `√C`. -/
theorem perfectSquare.note2_m (hC : 0 < C) {X₀ : ℕ} (h : 2 ^ m C > X₀ ∧ 2 * X₀ ≥ 2 ^ m C) :
    0 ≤ ((next C)^[m C] X₀ : ℚ) - √C ∧ ((next C)^[m C] X₀ : ℚ) - √C < 1 := by
  obtain ⟨k, e⟩ : ∃ k, m C = k + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by simp [e] at h; omega
  obtain ⟨h1, -, h2⟩ := note2 hC (X₀ := X₀) (by simpa using start hC h.2) k _ rfl
  refine e ▸ ⟨h1, h2.trans ?_⟩
  rw [div_lt_one (by positivity)]; exact_mod_cast e ▸ h.1

/-- B.4, note 3, with `√C ≤ X_i` for the text's `√C < X_i`. -/
theorem perfectSquare.note3 (hC : 0 < C) (h : √C ≤ X) :
    2 ^ m C ≤ 2 * √C ∧ X - √C ≤ (X ^ 2 - C) / 2 ^ m C ∧ (X ^ 2 < 2 ^ m C + C → X - √C < 1) := by
  have h1 := (sqrt_bounds hC).1
  have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) C)
  have h2 : X - √C ≤ (X ^ 2 - C) / 2 ^ m C := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨h1, h2, fun lt => h2.trans_lt ?_⟩
  rw [div_lt_one (by positivity), sub_lt_iff_lt_add]; exact_mod_cast lt

/-- B.4, note 3: `X₁ = √C` for `C = 4` and `X₀ = 2`. -/
theorem perfectSquare.note3_equality : (2 ^ m 4 > 2 ∧ 2 * 2 ≥ 2 ^ m 4) ∧ next 4 2 ^ 2 = 4 := by decide +kernel

private theorem until_spec (k : ℕ) (X : ℚ) (hX : 0 < X) (h : √C ≤ X) :
    √C ≤ «until» C k X ∧ «until» C k X ^ 2 < 2 ^ k + C := by
  fun_induction «until» C k X with
  | case1 X lt => exact ⟨h, lt⟩
  | case2 X _ ih => exact ih (next_pos hX) (sqrt_le_next hX)

/-- B.4: the test decides whether `C` is a square, from every `X₀` of step 4. There is none for `C = 0`. -/
theorem perfectSquare_iff {C X₀ : ℕ} (h) : perfectSquare C X₀ h ↔ IsSquare C := by
  have hC : 0 < C := Nat.pos_of_ne_zero (by rintro rfl; rw [show m 0 = 0 from rfl] at h; omega)
  have h0 : (0 : ℚ) < X₀ := by have := Nat.two_pow_pos (m C); exact_mod_cast (show 0 < X₀ by omega)
  obtain ⟨h1, h2⟩ := until_spec (m C) _ (next_pos h0) (sqrt_le_next (C := C) h0)
  have h3 := (note3 hC h1).2.2 h2
  simp only [perfectSquare, decide_eq_true_eq]
  refine ⟨fun e => Int.isSquare_natCast_iff.1 ⟨_, e.trans (sq _)⟩, ?_⟩
  rintro ⟨s, rfl⟩
  rw [Nat.cast_mul, Real.sqrt_mul_self (by positivity)] at h1 h3
  have : ⌊«until» (s * s) (m (s * s)) (next (s * s) X₀)⌋ = s :=
    Int.floor_eq_iff.2 ⟨by exact_mod_cast h1, by exact_mod_cast sub_lt_iff_lt_add'.1 h3⟩
  rw [show Rat.floor _ = (s : ℤ) from this]; simp [sq]

end

/-! ## B.5 The Jacobi symbol -/

open Sp800186 (factorTwos) in
/-- B.5, step 4: `k = 2^e k₁` with `k₁` odd. -/
theorem factorTwos_eq {k : ℕ} (h : k ≠ 0) :
    k = 2 ^ (factorTwos k).2 * (factorTwos k).1 ∧ (factorTwos k).1 % 2 = 1 := by
  fun_induction factorTwos k with
  | case1 k h q s e ih =>
    rw [e] at ih
    obtain ⟨h1, h2⟩ := ih (by omega)
    exact ⟨by rw [pow_succ', mul_assoc, ← h1]; omega, h2⟩
  | case2 => simp; omega

open Sp800186 (factorTwos) in
/-- B.5: the Jacobi symbol, for odd positive `n`. -/
theorem Jacobi_eq (a : ℤ) (n : ℕ) (odd : n % 2 = 1) : Jacobi a n odd = jacobiSym a n := by
  fun_induction Jacobi a n odd with
  | case1 a n odd _ r h =>
    rcases h with h | rfl
    · rw [jacobiSym.mod_left, ← coe_mod, h]; simp
    · simp
  | case2 a n odd _ r h h0 =>
    rw [jacobiSym.mod_left, ← coe_mod, h0]
    exact (jacobiSym.zero_left (by omega)).symm
  | case3 a n odd _ r h h0 a₁ e s s' n₁ ih =>
    obtain ⟨f, o⟩ := factorTwos_eq h0
    have two : jacobiSym 2 n ^ e = s := by
      rw [jacobiSym.at_two (Nat.odd_iff.2 odd), ZMod.χ₈_nat_eq_if_mod_eight, if_no (by omega)]
      simp only [s]; split <;> split <;> simp [Nat.even_iff, neg_one_pow_eq_ite, *]
    rw [ih, jacobiSym.mod_left a, ← coe_mod, f]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, two, ← jacobiSym.quadratic_reciprocity_if o odd]
    simp only [s', n₁, Int.natCast_mod, ← jacobiSym.mod_left, and_comm]
    split <;> simp [a₁]

/-- B.5, the example. -/
theorem Jacobi_example : Jacobi 5 3439601197 = -1 ∧ Jacobi 2 5 = -1 ∧ Jacobi 0 1 = 1 := by
  simp only [Jacobi_eq]; norm_num

/-! ## B.8, B.7 Sieves and trial division -/

/-- A loop whose pass for `x` sets entry `i` if `Q x` holds, and otherwise leaves it. -/
private theorem marks {α : Type} {n i : ℕ} (hi : i < n) (Q : α → Prop) {l : List α} {A : Vector Bool n}
    {f : α → Vector Bool n → Id (ForInStep (Vector Bool n))}
    (hf : ∀ x ∈ l, ∀ A, ∃ A', f x A = pure (.yield A') ∧ (A'[i] ↔ A[i] ∨ Q x)) :
    (forIn l A f).run[i] ↔ A[i] ∨ ∃ x ∈ l, Q x := by
  induction l generalizing A with
  | nil => simp
  | cons x l ih =>
    obtain ⟨A', e, h⟩ := hf x (by simp) A
    rw [List.forIn_cons, e, pure_bind, ih fun x hx => hf x (by simp [hx]), h]; simp [or_assoc]

/-- The loop that sets every `p`-th entry from `r` on. -/
private theorem stride {J i : ℕ} (hi : i < J + 1) (p : Positive) (r : ℕ) (A : Vector Bool (J + 1)) :
    (forIn (List.finRange (J / p + 1)) A fun (k : Fin _) (A : Vector Bool (J + 1)) => if h : r + k * p ≤ J then
      pure (.yield (A.set (r + k * p) 1)) else pure (.yield A) : Id (Vector Bool (J + 1))).run[i] ↔
      A[i] ∨ r ≤ i ∧ p.val ∣ i - r := by
  rw [marks hi fun k : Fin _ => r + k * p = i]
  · refine or_congr_right ⟨?_, fun ⟨le, k, e⟩ => ⟨⟨k, ?_⟩, List.mem_finRange _, by simp [mul_comm k]; omega⟩⟩
    · rintro ⟨k, -, rfl⟩; simp
    · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le p.2).2 (by rw [mul_comm]; omega))
  · intro k _ A; split
    · exact ⟨_, rfl, by simp [Vector.getElem_set]; tauto⟩
    · exact ⟨_, rfl, by simp; omega⟩

/-- B.8: entry `i` is set if and only if a member of the base divides `Y₀ + i`. -/
theorem getElem_sieve (base : List Positive) (Y₀ J i : ℕ) (hi : i < J + 1) :
    (sieve base Y₀ J)[i] ↔ ∃ p ∈ base, p.val ∣ Y₀ + i := by
  refine (marks hi (·.val ∣ Y₀ + i) fun p _ A => ?_).trans (by simp)
  have lt := Nat.mod_lt Y₀ p.2
  have key (le : p - Y₀ % p ≤ i) : p.val ∣ i - (p - Y₀ % p) ↔ p.val ∣ Y₀ + i := by
    have := Nat.div_add_mod Y₀ p
    rw [show Y₀ + i = p * (Y₀ / p + 1) + (i - (p - Y₀ % p)) by rw [mul_add]; omega,
      Nat.dvd_add_right (dvd_mul_right ..)]
  have low (h : i < p - Y₀ % p) : p.val ∣ Y₀ + i ↔ Y₀ % p = 0 ∧ i = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only; split <;> refine ⟨_, rfl, (stride hi ..).trans ?_⟩ <;> by_cases le : p - Y₀ % p ≤ i
  · rw [and_iff_right le, key le, Vector.getElem_set, if_no (by omega)]
  · rw [low (by omega), Vector.getElem_set, bit_one]; grind
  · rw [and_iff_right le, key le]
  · rw [low (by omega)]; grind

/-- B.8: the same for `Y₀ + i h`, where no prime of the base divides `h`. -/
theorem getElem_sieveProgression {base : List Positive} {h : ℕ} (hb : ∀ p ∈ base, p.val.Prime ∧ ¬p.val ∣ h)
    (Y₀ J i : ℕ) (hi : i < J + 1) : (sieveProgression base Y₀ h J)[i] ↔ ∃ p ∈ base, p.val ∣ Y₀ + i * h := by
  refine (marks hi (·.val ∣ Y₀ + i * h) fun p hp A => ?_).trans (by simp)
  obtain ⟨prime, nd⟩ := hb p hp
  obtain ⟨T', e⟩ : ∃ T', inverse (h % p) p = some T' := Option.ne_none_iff_exists'.1 (mt inverse_eq_none.1 (not_not.2
    ⟨Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero nd), Nat.mod_lt _ p.2,
      by rw [← Nat.gcd_rec]; exact prime.coprime_iff_not_dvd.2 nd⟩))
  simp only [e]
  refine ⟨_, rfl, (stride hi ..).trans (or_congr_right ?_)⟩
  have := Fact.mk prime
  have inv : (h : ZMod p) * T' = 1 := by
    have := congrArg (Nat.cast (R := ZMod p)) (inverse_eq_some.1 e).2.2.2
    simpa using this
  generalize hr : (-(Y₀ % p : ℕ) * (T' : ℤ)) mod p = r
  have hr : (r : ZMod p) = -Y₀ * T' := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 ((mod_eq_iff ..).1 hr)
    simpa [sub_eq_zero, eq_comm] using this
  have : p.val ∣ Y₀ + i * h ↔ r ≡ i [MOD p] := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, hr]; push_cast
    exact ⟨fun e => by linear_combination -T' * e + i * inv, fun e => by linear_combination -h * e - Y₀ * inv⟩
  rw [this]
  exact ⟨fun ⟨le, d⟩ => (Nat.modEq_iff_dvd' le).2 d, fun e =>
    have le := (Nat.mod_eq_of_lt r.isLt).symm.trans_le (e.le.trans (Nat.mod_le ..))
    ⟨le, (Nat.modEq_iff_dvd' le).1 e⟩⟩

/-- B.8, step 4: a marked number is composite, unless it is 0 or itself in the base. -/
theorem not_prime_of_sieve {base : List Positive} (hb : ∀ p ∈ base, p.val.Prime) {Y₀ J i : ℕ} {hi : i < J + 1}
    (h : (sieve base Y₀ J)[i]) : (Y₀ + i).Prime ↔ Y₀ + i ∈ base.map (·.val) := by
  obtain ⟨p, hp, d⟩ := (getElem_sieve ..).1 h
  refine ⟨fun prime => List.mem_map.2 ⟨p, hp, (Nat.prime_dvd_prime_iff_eq (hb p hp) prime).1 d⟩, fun m => ?_⟩
  obtain ⟨q, hq, e⟩ := List.mem_map.1 m
  exact e ▸ hb q hq

/-- B.8, steps 4 and 5: the primes 2 and 3 are marked. -/
theorem sieve_marks_base : (sieve [⟨2, by decide⟩, ⟨3, by decide⟩] 2 3).toList = [1, 1, 1, 0] ∧
    (sieveProgression [⟨3, by decide⟩] 3 2 3).toList = [1, 0, 0, 1] := by decide +kernel

private theorem exists_prime_le_sqrt {c L : ℕ} (h : 2 ≤ c) (hL : c ≤ L) (lt : L.sqrt < c) :
    (∃ p ≤ L.sqrt, p.Prime ∧ p ∣ c) ↔ ¬c.Prime := by
  refine ⟨fun ⟨p, le, hp, d⟩ prime => ?_, fun h' => ⟨_, Nat.le_sqrt'.2 ((Nat.minFac_sq_le_self (by omega) h').trans hL),
    Nat.minFac_prime (by omega), c.minFac_dvd⟩⟩
  have := (Nat.prime_dvd_prime_iff_eq hp prime).1 d
  omega

private theorem mem_of_map {L : ℕ} (e : (primesUpTo L).map (·.val) = (List.range (L + 1)).filter Nat.Prime) (c : ℕ) :
    (∃ p ∈ primesUpTo L, p.val ∣ c) ↔ ∃ p ≤ L, p.Prime ∧ p ∣ c := by
  have (p : ℕ) := congrArg (p ∈ ·) e
  simp at this
  grind

/-- B.7, step 1: the primes up to `L`, in increasing order. -/
theorem primesUpTo_eq (L : ℕ) : (primesUpTo L).map (·.val) = (List.range (L + 1)).filter Nat.Prime := by
  fun_induction primesUpTo L with
  | case1 L h => interval_cases L <;> rfl
  | case2 L h base array ih =>
    have lt : L.sqrt < L := Nat.sqrt_lt_self (by omega)
    have pos : 0 < L.sqrt := Nat.sqrt_pos.2 (by omega)
    rw [List.map_append, ih, show L + 1 = L.sqrt + 1 + (L - (L.sqrt + 1) + 1) by omega,
      List.range_add (n := L.sqrt + 1), List.filter_append, ← List.map_coe_finRange_eq_range (n := L - _ + 1),
      List.map_map, List.map_map, List.filter_map]
    congr 2
    refine List.filter_congr fun i _ => ?_
    have := (getElem_sieve base (L.sqrt + 1) _ i i.isLt).trans ((mem_of_map ih _).trans
      (exists_prime_le_sqrt (by omega) (by omega) (by omega)))
    simp only [array, Function.comp, Fin.getElem_fin, bit_zero]; grind

/-- B.7, step 1, and B.3: the members of the table. -/
theorem mem_primesUpTo {L : ℕ} {p : Positive} : p ∈ primesUpTo L ↔ p.val ≤ L ∧ p.val.Prime := by
  simpa [Nat.lt_succ_iff, p.2] using congrArg (p.val ∈ ·) (primesUpTo_eq L)

/-- B.7: trial division decides whether `c ≥ 2` is prime. -/
theorem trialDivision_iff {c : ℕ} (h : 2 ≤ c) : trialDivision c ↔ c.Prime := by
  have := (mem_of_map (primesUpTo_eq _) c).trans (exists_prime_le_sqrt h le_rfl (Nat.sqrt_lt_self h))
  simp only [trialDivision, this]; simp

/-- B.7, step 2: the table may hold other numbers between 1 and `c`, and the GCD may stand for the division. -/
theorem prime_iff_of_table {c : ℕ} (h : 2 ≤ c) {table : Set ℕ} (primes : ∀ p ≤ c.sqrt, p.Prime → p ∈ table)
    (range : ∀ n ∈ table, 1 < n ∧ n < c) :
    (c.Prime ↔ ∀ n ∈ table, ¬n ∣ c) ∧ (c.Prime ↔ ∀ n ∈ table, n.gcd c = 1) := by
  have h1 (hc : c.Prime) (n) (hn : n ∈ table) : n.gcd c = 1 :=
    (Nat.coprime_of_lt_prime (by have := range n hn; omega) (range n hn).2 hc).symm
  have h2 (h : ∀ n ∈ table, n.gcd c = 1) (n) (hn : n ∈ table) (d : n ∣ c) : False := by
    have := h n hn; have := range n hn; rw [Nat.gcd_eq_left d] at *; omega
  have h3 (h' : ∀ n ∈ table, ¬n ∣ c) : c.Prime := by_contra fun hc =>
    have ⟨p, le, hp, d⟩ := (exists_prime_le_sqrt h le_rfl (Nat.sqrt_lt_self h)).2 hc
    h' p (primes p le hp) d
  exact ⟨⟨fun hc => h2 (h1 hc), h3⟩, h1, fun h => h3 (h2 h)⟩

/-- B.7: 0 and 1 are declared prime. -/
theorem trialDivision_zero_one : trialDivision 0 ∧ trialDivision 1 := by
  constructor <;> rw [trialDivision, primesUpTo] <;> simp

end Standards.Fips186
