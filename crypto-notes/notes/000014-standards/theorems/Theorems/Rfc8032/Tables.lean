import Theorems.Rfc8032.Generic
import Theorems.Rfc8032.Ed25519
import Theorems.Rfc8032.Ed448

/-! RFC 8032, Tables 1 and 2: section 5 against section 3 with the parameters of the tables. -/
namespace Standards.Rfc8032
open Rfc7748 Edwards

/-- The bits of a string of octets, as in section 2. -/
def bitString {n : ℕ} (X : Vector Byte n) : Vector Bool (8 * n) := first (8 * n) (bitsOfBytesLsb X)

private theorem toList_bitString {n : ℕ} (X : Vector Byte n) : (bitString X).toList = bitsOfBytesLsb X := by
  simp [bitString, List.take_of_length_le]

private theorem bits_append (X Y : Bytes) : bitsOfBytesLsb (X ++ Y) = bitsOfBytesLsb X ++ bitsOfBytesLsb Y :=
  List.flatMap_append

private theorem bits_inj {X Y : Bits} (len : X.length = Y.length) (h : natOfBitsLsb X = natOfBitsLsb Y) : X = Y :=
  List.ext_getElem len fun i _ _ => by
    have : _ = _ := congrArg (·.testBit i) h
    rwa [testBit_natOfBitsLsb, testBit_natOfBitsLsb, List.getElem?_eq_getElem ‹_›, List.getElem?_eq_getElem ‹_›] at this

private theorem bits_second {n : ℕ} (X : Vector Byte (n + n)) :
    ((bitsOfBytesLsb X).drop (8 * n)).take (8 * n) = bitsOfBytesLsb ((X.toList.drop n).take n) := by
  conv_lhs => rw [← List.take_append_drop n X.toList, bits_append, List.drop_left' (by simp)]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]

namespace EdDSA
variable {p b : ℕ} [NeZero p] {X : EdDSA p b}

omit [NeZero p] in
/-- The bits of the secret scalar. -/
theorem testBit_s (h : Vector Bool (2 * b)) (i : ℕ) :
    (X.s h).testBit i = (decide (i = X.n) || decide (X.c ≤ i) && decide (i < X.n) && (natOfBitsLsb h).testBit i) := by
  have sum (n : ℕ) (hn : n ≤ 2 * b) : (((List.finRange n).filter (X.c ≤ ·.val)).map
      fun i => 2 ^ i.val * h[i.val].toNat).sum = natOfBitsLsb h % 2 ^ n / 2 ^ X.c * 2 ^ X.c := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      have bit : natOfBitsLsb h / 2 ^ n % 2 = h[n].toNat := by
        rw [← Nat.toNat_testBit, testBit_natOfBitsLsb]; simp [show n < 2 * b by omega]
      rw [List.finRange_succ_last, List.filter_append, List.map_append, List.sum_append, List.filter_map, List.map_map]
      refine (congrArg (· + _) (ih (by omega))).trans ?_
      by_cases hc : X.c ≤ n
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
        rw [Nat.mod_pow_succ, bit, pow_add 2 X.c k, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
        simp; ring
      · have lt (m) (hm : m ≤ X.c) : natOfBitsLsb h % 2 ^ m / 2 ^ X.c = 0 :=
          Nat.div_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by omega) hm))
        simp [hc, lt n (by omega), lt (n + 1) (by omega)]
  have lt : natOfBitsLsb h % 2 ^ X.n / 2 ^ X.c * 2 ^ X.c < 2 ^ X.n :=
    (Nat.div_mul_le_self ..).trans_lt (Nat.mod_lt _ (by positivity))
  have := Nat.two_pow_add_eq_or_of_lt lt 1
  rw [mul_one] at this
  rw [s, sum _ (by have := X.sizes; omega), this]
  by_cases hc : X.c ≤ i <;>
    simp [Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow, hc, eq_comm (a := i)]

omit [NeZero p] in
/-- Items 5 and 6: the scalar is a multiple of `2^c` and has exactly `n + 1` bits. -/
theorem s_range (hc : X.c ≤ X.n) (h : Vector Bool (2 * b)) : 2 ^ X.c ∣ X.s h ∧ 2 ^ X.n ≤ X.s h ∧ X.s h < 2 ^ (X.n + 1) := by
  refine ⟨Nat.dvd_of_mod_eq_zero (Nat.eq_of_testBit_eq fun i => ?_), Nat.le_add_right ..,
    Nat.lt_pow_two_of_testBit _ fun i hi => ?_⟩
  · by_cases hi : i < X.c <;> simp [Nat.testBit_mod_two_pow, testBit_s, hi]; omega
  · simp [testBit_s]; omega

/-- The encoding of points in terms of numbers, if field elements are encoded in little-endian form. -/
private theorem nat_encPoint [GF.OddPrime p] (h : ∀ x, natOfBitsLsb (X.encoding x) = x.val) (x y : GF p) :
    natOfBitsLsb (X.encPoint (x, y)) = y.val + 2 ^ (b - 1) * (x.val % 2) := by
  have := negative_iff_odd h x
  rw [toList_encPoint, natOfBitsLsb_append, h, Vector.length_toList]
  congr 2
  cases e : X.negative x <;> simp [e, natOfBitsLsb] at this ⊢ <;> omega

omit [NeZero p] in
private theorem nat_encInt (S : GF X.L) : natOfBitsLsb (X.encInt S) = S.val := by
  simp [encInt, natOfBitsLsb_bitsLsb]

end EdDSA

namespace Ed25519
variable (v : Scheme)

theorem table1 : p = 2 ^ 255 - 19 ∧ edwards25519.cofactor = 2 ^ 3 ∧ d = -121665 / 121666 ∧
    d.val = 37095705934669439343138083508754565189542113879843219016388785533085940283555 ∧ edwards25519.a = -1 ∧
    B.1.val = 15112221349535400772501151409588531511454012693041857206046113283949847762202 ∧
    B.2.val = 46316835694926478169428394003475163141307993866256225615783033603165251855960 ∧
    L = 2 ^ 252 + 27742317777372353535851937790883648493 := by decide +kernel

private theorem encoding_eq (x : F) : natOfBitsLsb (v.parameters.encoding x) = x.val := natOfBitsLsb_bitsLsb _

theorem valid : v.parameters.Valid where
  size := by decide +kernel
  encoding x y h := GF.ext (by rw [← encoding_eq v, h, encoding_eq])
  c := .inr rfl
  n := ⟨show 3 ≤ 254 by omega, show 254 < 256 by omega⟩
  d := Complete.d (E := edwards25519)
  a := ⟨Complete.a_ne (E := edwards25519), Complete.a (E := edwards25519)⟩
  B := ⟨show B ≠ (0, 1) by decide +kernel, edwards25519.base.2⟩
  L := ⟨primes25519.2.1, show Odd L by decide +kernel,
    (Point.val_nsmul L edwards25519.base).symm.trans
      (congrArg (·.1) (order_edwards25519.1 ▸ addOrderOf_nsmul_eq_zero edwards25519.base)),
    order_edwards25519.2.symm⟩

theorem encode_eq_generic (P : F × F) : bitString (encode P) = v.parameters.encPoint P := by
  rw [← Vector.toList_inj, toList_bitString]
  refine bits_inj (by simp) ?_
  rw [natOfBitsLsb_bitsOfBytesLsb, nat_encode, EdDSA.nat_encPoint (encoding_eq v)]

/-- The scalar is that of 3.2 for the hash of the key without a prefix. -/
theorem secretScalar_eq_generic (k : Vector Byte 32) :
    secretScalar k = v.parameters.s (bitString (SHA512 k (by bound))) := by
  suffices ∀ h : Vector Byte 64, (let b := first 32 h.toList
      let b := b.set 0 (b[0] &&& 0xF8)
      let b := b.set 31 (b[31] &&& 0x7F)
      natOfBytesLE (b.set 31 (b[31] ||| 0x40))) = v.parameters.s (bitString h) by
    rw [← this]; simp only [secretScalar, Id.run_pure]
  intro h
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [EdDSA.testBit_s, toList_bitString, natOfBitsLsb_bitsOfBytesLsb]
  simp only [testBit_natOfBytesLE, Vector.getElem_set, getElem_first, Vector.getElem_toList,
    show v.parameters.n = 254 from rfl, show v.parameters.c = 3 from rfl]
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < 8 ∧ i = 8 * q + j := ⟨i / 8, i % 8, by omega, by omega⟩
  simp only [show (8 * q + j) / 8 = q by omega, show (8 * q + j) % 8 = j by omega]
  obtain rfl | rfl | h₁ | h₁ : q = 0 ∨ q = 31 ∨ 0 < q ∧ q < 31 ∨ 31 < q := by omega
  · interval_cases j <;> simp
  · interval_cases j <;> simp
  · simp [show q < 32 by omega, show q < 64 by omega, show 31 ≠ q by omega, show 0 ≠ q by omega,
      show 8 * q + j ≠ 254 by omega, show 3 ≤ 8 * q + j by omega, show 8 * q + j < 254 by omega]
  · simp [show ¬q < 32 by omega, show 8 * q + j ≠ 254 by omega, show ¬8 * q + j < 254 by omega]

private theorem H_eq (x : Bytes) (h) :
    natOfBitsLsb (v.parameters.H (bitsOfBytesLsb x) h) = natOfBytesLE (v.H x (by simp [Scheme.parameters] at h; omega)) := by
  rw [← natOfBitsLsb_bitsOfBytesLsb, ← toList_bitString]
  simp only [Scheme.parameters, octets_bits]
  rfl

private theorem PH_eq (M : Bytes) (h) :
    v.parameters.PH (bitsOfBytesLsb M) h = bitsOfBytesLsb (v.PH M (by simp [Scheme.parameters] at h; omega)) := by
  cases v <;> simp only [Scheme.parameters, octets_bits] <;> rfl

/-- The limit of the parameters admits the messages of section 5, and for Ed25519ctx no others. -/
theorem short_generic (M : Bytes) : (Short M → v.parameters.Short (bitsOfBytesLsb M)) ∧
    ∀ C, (Scheme.Ed25519ctx C).parameters.Short (bitsOfBytesLsb M) ↔ Short M := by
  have max (v : Scheme) : 8 * (2 ^ 125 - 290) < v.parameters.max ∧ v.parameters.max ≤ 8 * (2 ^ 125 - 289) := by
    simp only [Scheme.parameters]; omega
  have key (v : Scheme) (h : Short M) : v.parameters.Short (bitsOfBytesLsb M) := by
    have := max v
    refine ⟨by rw [length_bitsOfBytesLsb]; omega, ?_⟩
    rw [PH_eq, length_bitsOfBytesLsb]
    cases v <;> simp only [Scheme.PH, Vector.length_toList] <;> omega
  refine ⟨key v, fun C => ⟨fun ⟨_, h⟩ => ?_, key _⟩⟩
  have := max (.Ed25519ctx C)
  rw [PH_eq, length_bitsOfBytesLsb] at h
  simp only [Scheme.PH] at h
  omega

private theorem encInt_eq (S : GF L) : bitsOfBytesLsb (S.bytesLE 32) = v.parameters.encInt S :=
  bits_inj (by simp) (by
    rw [natOfBitsLsb_bitsOfBytesLsb, nat_bytesLE]; exact (EdDSA.nat_encInt (X := v.parameters) S).symm)

private theorem mul_B (n : ℕ) : mul n B = v.parameters.E.mul n v.parameters.B :=
  (mul_eq n edwards25519.base).trans (Point.val_nsmul ..)

/-- Section 3 hashes the key with the prefix, and so gives another key unless the two scalars agree modulo `L`. -/
theorem publicKey_eq_generic_iff (k : Vector Byte 32) :
    bitString (publicKey k) = v.parameters.publicKey (bitString k) ↔
      secretScalar k ≡ v.parameters.s (bitString (v.H k (by bound))) [MOD L] := by
  have hash (h) : v.parameters.H (bitString k) h = bitString (v.H k (by bound)) := by
    simp only [Scheme.parameters, toList_bitString, octets_bits]; rfl
  rw [EdDSA.publicKey, hash, EdDSA.A, ← mul_B, ← encode_eq_generic, publicKey, ← Vector.toList_inj, toList_bitString,
    toList_bitString, bitsOfBytesLsb_injective.eq_iff, Vector.toList_inj, show B = edwards25519.base.1 from rfl, mul_eq,
    mul_eq, show L = _ from order_edwards25519.1.symm, ← nsmul_eq_nsmul_iff_modEq]
  exact ⟨encode_inj, fun h => by rw [h]⟩

/-- Signing is that of 3.3 for the hash of the key without a prefix. -/
theorem sign_eq_pureSign (k : Vector Byte 32) (M : Bytes) (hM : Short M) (h : v.parameters.Short (bitsOfBytesLsb M)) :
    bitString (sign v k M hM) =
      v.parameters.pureSign (bitString (SHA512 k (by bound))) (v.parameters.PH (bitsOfBytesLsb M) h.1) h.2 := by
  have red (n : ℕ) : mul (n % L) B = mul n B := by
    rw [show B = edwards25519.base.1 from rfl, mul_eq, mul_eq, show L = _ from order_edwards25519.1.symm, mod_addOrderOf_nsmul]
  have S (r k s : ℕ) : GF.ofNat L (r + k % L * s) = GF.ofNat L (r + k * s) :=
    GF.ext (by simp [GF.val_ofNat, Nat.add_mod])
  have scalar := secretScalar_eq_generic v k
  have second := bits_second (n := 32) (SHA512 k (by bound))
  rw [← toList_bitString] at second
  generalize bitString (SHA512 k (by bound)) = hash at scalar second ⊢
  rw [← Vector.toList_inj, toList_bitString]
  simp only [sign, publicKey, EdDSA.pureSign, EdDSA.A, Vector.toList_cast, Vector.toList_append, red, S, ← scalar,
    ← mul_B, ← encode_eq_generic, toList_bitString, toList_first, second, PH_eq, ← bits_append, H_eq]
  rw [bits_append]
  exact congrArg _ (encInt_eq ..)

/-- Verification with the multiplied equation is that of 3.4. -/
theorem verify_eq_generic (A : Vector Byte 32) (M : Bytes) (σ : Vector Byte 64) (hM : Short M)
    (h : v.parameters.Short (bitsOfBytesLsb M)) :
    verify .multiplied v A M σ hM = v.parameters.verify (bitString A) (bitsOfBytesLsb M) (bitString σ) h := by
  rw [Bool.eq_iff_iff, verify_iff]
  refine Iff.trans (exists₃_congr fun A' R' S => ?_) (valid v).pureVerify_iff.symm
  simp only [← encode_eq_generic, ← encInt_eq v S, ← Vector.toList_inj, toList_bitString, PH_eq, ← bits_append,
    bitsOfBytesLsb_injective.eq_iff, Vector.toList_append, H_eq]
  rfl

private theorem H_key (k : Vector Byte 32) (h) :
    Scheme.Ed25519.parameters.H (bitString k) h = bitString (SHA512 k (by bound)) := by
  simp only [Scheme.parameters, toList_bitString, octets_bits]; rfl

/-- For Ed25519 itself, the prefix is empty and section 5 is section 3. -/
theorem publicKey_eq_generic (k : Vector Byte 32) :
    bitString (publicKey k) = Scheme.Ed25519.parameters.publicKey (bitString k) := by
  rw [EdDSA.publicKey, H_key, EdDSA.A, ← secretScalar_eq_generic, ← mul_B, ← encode_eq_generic, publicKey]

theorem sign_eq_generic (k : Vector Byte 32) (M : Bytes) (hM : Short M) (h) :
    bitString (sign .Ed25519 k M hM) = Scheme.Ed25519.parameters.sign (bitString k) (bitsOfBytesLsb M) h := by
  rw [EdDSA.sign, H_key, sign_eq_pureSign _ _ _ _ h]

/-- 8.6: two schemes, or two contexts, never hash the same input to get `k`. -/
theorem scheme_inj {v w : Scheme} {R R' : edwards25519.Point} {M M' : Bytes}
    (h : v.dom2 ++ (encode R.1 ++ M) = w.dom2 ++ (encode R'.1 ++ M')) : v = w := by
  have point {R : edwards25519.Point} {x C M M'} : (encode R.1).toList ++ M ≠ dom2 x C ++ M' := fun h => by
    have no := prefix_not_point
    have len := length_ascii.1
    have yes := (decode_eq_some (P := R.1)).2 ⟨R.2, rfl⟩
    rw [dom2] at h
    generalize ascii _ = X, encode R.1 = s at *
    simp only [List.append_assoc] at h
    obtain rfl := (List.append_inj h (by simp [len])).1
    have no := no len.ge
    rw [show first 32 s.toList _ = s by simp [← Vector.toList_inj], yes] at no
    cases no
  have both {x x' C C' M M'} (h : dom2 x C ++ M = dom2 x' C' ++ M') : x = x' ∧ C = C' :=
    context_inj (M := M) (M' := M') (List.append_cancel_left (by simpa only [dom2, List.append_assoc] using h))
  cases v <;> cases w <;> simp only [Scheme.dom2, List.nil_append] at h
  exacts [rfl, absurd h point, absurd h point, absurd h.symm point, congrArg _ (both h).2, absurd (both h).1 (by decide),
    absurd h.symm point, absurd (both h).1 (by decide), congrArg _ (both h).2]

end Ed25519

namespace Ed448
variable (v : Scheme) {max : ℕ} (hm : 456 < max)
set_option exponentiation.threshold 446

theorem table2 : p = 2 ^ 448 - 2 ^ 224 - 1 ∧ edwards448.cofactor = 2 ^ 2 ∧ d = -39081 ∧ edwards448.a = 1 ∧
    B.1.val = 224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710 ∧
    B.2.val = 298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660 ∧
    L = 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885 := by decide +kernel

private theorem encoding_eq (x : F) : natOfBitsLsb ((v.parameters max hm).encoding x) = x.val := natOfBitsLsb_bitsLsb _

theorem valid : (v.parameters max hm).Valid where
  size := by decide +kernel
  encoding x y h := GF.ext (by rw [← encoding_eq v hm, h, encoding_eq])
  c := .inl rfl
  n := ⟨show 2 ≤ 447 by omega, show 447 < 456 by omega⟩
  d := Complete.d (E := edwards448)
  a := ⟨Complete.a_ne (E := edwards448), Complete.a (E := edwards448)⟩
  B := ⟨show B ≠ (0, 1) by decide +kernel, edwards448.base.2⟩
  L := ⟨primes448.2.1, show Odd L by decide +kernel,
    (Point.val_nsmul L edwards448.base).symm.trans
      (congrArg (·.1) (order_edwards448.1 ▸ addOrderOf_nsmul_eq_zero edwards448.base)),
    order_edwards448.2.symm⟩

theorem encode_eq_generic (P : F × F) : bitString (encode P) = (v.parameters max hm).encPoint P := by
  rw [← Vector.toList_inj, toList_bitString]
  refine bits_inj (by simp) ?_
  rw [natOfBitsLsb_bitsOfBytesLsb, nat_encode, EdDSA.nat_encPoint (encoding_eq v hm)]

/-- The scalar is that of 3.2 for the hash of the key without a prefix. -/
theorem secretScalar_eq_generic (k : Vector Byte 57) :
    secretScalar k = (v.parameters max hm).s (bitString (SHAKE256 k 114)) := by
  suffices ∀ h : Vector Byte 114, (let b := first 57 h.toList
      let b := b.set 0 (b[0] &&& 0xFC)
      let b := b.set 56 0
      natOfBytesLE (b.set 55 (b[55] ||| 0x80))) = (v.parameters max hm).s (bitString h) by
    rw [← this]; simp only [secretScalar, Id.run_pure]
  intro h
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [EdDSA.testBit_s, toList_bitString, natOfBitsLsb_bitsOfBytesLsb]
  simp only [testBit_natOfBytesLE, Vector.getElem_set, getElem_first, Vector.getElem_toList,
    show (v.parameters max hm).n = 447 from rfl, show (v.parameters max hm).c = 2 from rfl]
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < 8 ∧ i = 8 * q + j := ⟨i / 8, i % 8, by omega, by omega⟩
  simp only [show (8 * q + j) / 8 = q by omega, show (8 * q + j) % 8 = j by omega]
  obtain rfl | rfl | rfl | h₁ | h₁ : q = 0 ∨ q = 55 ∨ q = 56 ∨ 0 < q ∧ q < 55 ∨ 56 < q := by omega
  · interval_cases j <;> simp
  · interval_cases j <;> simp
  · interval_cases j <;> simp
  · simp [show q < 57 by omega, show q < 114 by omega, show 55 ≠ q by omega, show 56 ≠ q by omega, show 0 ≠ q by omega,
      show 8 * q + j ≠ 447 by omega, show 2 ≤ 8 * q + j by omega, show 8 * q + j < 447 by omega]
  · simp [show ¬q < 57 by omega, show 8 * q + j ≠ 447 by omega, show ¬8 * q + j < 447 by omega]

private theorem H_eq (x : Bytes) (h) :
    natOfBitsLsb ((v.parameters max hm).H (bitsOfBytesLsb x) h) = natOfBytesLE (v.H x) := by
  rw [← natOfBitsLsb_bitsOfBytesLsb, ← toList_bitString]
  simp only [Scheme.parameters, octets_bits]
  rfl

private theorem PH_eq (M : Bytes) (h) :
    (v.parameters max hm).PH (bitsOfBytesLsb M) h = bitsOfBytesLsb (v.PH M) := by
  cases v <;> simp only [Scheme.parameters, Scheme.PH, octets_bits]

private theorem encInt_eq (S : GF L) : bitsOfBytesLsb (S.bytesLE 57) = (v.parameters max hm).encInt S :=
  bits_inj (by simp) (by
    rw [natOfBitsLsb_bitsOfBytesLsb, nat_bytesLE]; exact (EdDSA.nat_encInt (X := v.parameters max hm) S).symm)

private theorem mul_B (n : ℕ) : mul n B = (v.parameters max hm).E.mul n (v.parameters max hm).B :=
  (mul_eq n edwards448.base).trans (Point.val_nsmul ..)

/-- Section 3 hashes the key with the prefix, and so gives another key unless the two scalars agree modulo `L`. -/
theorem publicKey_eq_generic_iff (k : Vector Byte 57) :
    bitString (publicKey k) = (v.parameters max hm).publicKey (bitString k) ↔
      secretScalar k ≡ (v.parameters max hm).s (bitString (v.H k)) [MOD L] := by
  have hash (h) : (v.parameters max hm).H (bitString k) h = bitString (v.H k) := by
    simp only [Scheme.parameters, toList_bitString, octets_bits]; rfl
  rw [EdDSA.publicKey, hash, EdDSA.A, ← mul_B, ← encode_eq_generic, publicKey, ← Vector.toList_inj, toList_bitString,
    toList_bitString, bitsOfBytesLsb_injective.eq_iff, Vector.toList_inj, show B = edwards448.base.1 from rfl, mul_eq,
    mul_eq, show L = _ from order_edwards448.1.symm, ← nsmul_eq_nsmul_iff_modEq]
  exact ⟨encode_inj, fun h => by rw [h]⟩

/-- Signing is that of 3.3 for the hash of the key without a prefix. -/
theorem sign_eq_pureSign (k : Vector Byte 57) (M : Bytes) (h : (v.parameters max hm).Short (bitsOfBytesLsb M)) :
    bitString (sign v k M) =
      (v.parameters max hm).pureSign (bitString (SHAKE256 k 114)) ((v.parameters max hm).PH (bitsOfBytesLsb M) h.1) h.2 := by
  have red (n : ℕ) : mul (n % L) B = mul n B := by
    rw [show B = edwards448.base.1 from rfl, mul_eq, mul_eq, show L = _ from order_edwards448.1.symm, mod_addOrderOf_nsmul]
  have S (r k s : ℕ) : GF.ofNat L (r + k % L * s) = GF.ofNat L (r + k * s) :=
    GF.ext (by simp [GF.val_ofNat, Nat.add_mod])
  have scalar := secretScalar_eq_generic v hm k
  have second := bits_second (n := 57) (SHAKE256 k 114)
  rw [← toList_bitString] at second
  generalize bitString (SHAKE256 k 114) = hash at scalar second ⊢
  rw [← Vector.toList_inj, toList_bitString]
  simp only [sign, publicKey, EdDSA.pureSign, EdDSA.A, Vector.toList_cast, Vector.toList_append, red, S, ← scalar,
    ← mul_B, ← encode_eq_generic, toList_bitString, toList_first, second, PH_eq, ← bits_append, H_eq]
  rw [bits_append]
  exact congrArg _ (encInt_eq ..)

/-- Verification with the multiplied equation is that of 3.4. -/
theorem verify_eq_generic (A : Vector Byte 57) (M : Bytes) (σ : Vector Byte 114)
    (h : (v.parameters max hm).Short (bitsOfBytesLsb M)) :
    verify .multiplied v A M σ = (v.parameters max hm).verify (bitString A) (bitsOfBytesLsb M) (bitString σ) h := by
  rw [Bool.eq_iff_iff, verify_iff]
  refine Iff.trans (exists₃_congr fun A' R' S => ?_) (valid v hm).pureVerify_iff.symm
  simp only [← encode_eq_generic, ← encInt_eq v hm S, ← Vector.toList_inj, toList_bitString, PH_eq, ← bits_append,
    bitsOfBytesLsb_injective.eq_iff, Vector.toList_append, H_eq]
  rfl

/-- 8.6: two schemes, or two contexts, never hash the same input. -/
theorem scheme_inj {v w : Scheme} {M M' : Bytes} (h : v.dom4 ++ M = w.dom4 ++ M') : v = w := by
  have both {x x' C C' M M'} (h : dom4 x C ++ M = dom4 x' C' ++ M') : x = x' ∧ C = C' :=
    context_inj (M := M) (M' := M') (List.append_cancel_left (by simpa only [dom4, List.append_assoc] using h))
  cases v <;> cases w
  exacts [congrArg _ (both h).2, absurd (both h).1 (by decide), absurd (both h).1 (by decide), congrArg _ (both h).2]

end Ed448
end Standards.Rfc8032
