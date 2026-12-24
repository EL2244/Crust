import Theorems.Rfc8032.Ed25519
import Theorems.Rfc9381.ECVRF

/-! Sections 5.5 and 5.4.5, the ciphersuites on edwards25519. -/
namespace Standards.Rfc9381
open Rfc8017 Rfc7748 Rfc8032

attribute [local irreducible] Ed25519.encode Ed25519.decode Ed25519.mul Fips180.SHA512

noncomputable def EDWARDS25519_SHA512.model : EDWARDS25519_SHA512.Model edwards25519.Point where
  val := Subtype.val
  base := edwards25519.base
  injective := Subtype.val_injective
  val_zero := rfl
  val_sub := Edwards.Point.val_sub
  val_nsmul k P := (Ed25519.mul_eq k P).symm
  val_base := rfl
  prime := primes25519.2.1
  order := order_edwards25519.1
  card := order_edwards25519.2
  coprime := by decide +kernel
  int_to_string {a len s} := by
    change (I2OSP a len).map _ = _ ↔ natOfBytesLE _ = _
    simp only [Option.map_eq_some_iff, I2OSP_eq_some, OS2IP, natOfBytesBE]
    exact ⟨by rintro ⟨_, rfl, rfl⟩; simp [Vector.toList_reverse],
      fun e => ⟨s.reverse, by simpa [Vector.toList_reverse], by simp⟩⟩
  fits h := (Option.isSome_map ..).trans (by simp [I2OSP, h])
  on_curve e := by
    obtain ⟨_, e⟩ := Option.dite_none_right_eq_some.1 e
    exact ⟨⟨_, (Ed25519.decode_eq_some.1 e).1⟩, rfl⟩
  string_to_point P := Option.dite_none_right_eq_some.2 ⟨Vector.length_toList, Ed25519.decode_eq_some.2 ⟨P.2, rfl⟩⟩
  canonical _ e := by
    obtain ⟨_, e⟩ := Option.dite_none_right_eq_some.1 e
    exact congrArg Vector.toList (Ed25519.decode_eq_some.1 e).2

noncomputable def ECVRF_EDWARDS25519_SHA512_ELL2.model : ECVRF_EDWARDS25519_SHA512_ELL2.Model edwards25519.Point :=
  EDWARDS25519_SHA512.model.withSuite [0x04] EDWARDS25519_SHA512.sizes

theorem EDWARDS25519_sizes : let S := EDWARDS25519_SHA512
    256 ^ (S.fLen - 1) < p25519 ∧ p25519 < 256 ^ S.fLen ∧ S.qLen = 32 ∧ S.cofactor = edwards25519.cofactor ∧
      S.ptLen = S.fLen ∧ S.Hash.L = 64 ∧ ∀ P, (S.point_to_string P).length = S.ptLen :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, fun _ => Vector.length_toList⟩

theorem EDWARDS25519_keys (SK) : ECVRF_EDWARDS25519_SHA512_TAI.PK_string SK = Ed25519.publicKey SK := by
  unfold Ed25519.publicKey; rfl

/-- The secret scalar is not reduced, and is not zero modulo `q`. -/
theorem not_dvd_secretScalar (SK) : ¬Ed25519.L ∣ Ed25519.secretScalar SK := by
  simp only [Ed25519.secretScalar, Id.run_pure]
  generalize first 32 _ _ = b
  generalize e : natOfBytesLE _ = x
  have bit (i) : x.testBit i = _ := e ▸ testBit_natOfBytesLE _ i
  have lt : x < 2 ^ 255 := Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [bit]; split_ifs
    · obtain rfl : i = 255 := by omega
      simp
    · rfl
  have pos : 0 < x := Nat.pos_of_ne_zero fun e => by simpa [e] using bit 254
  have eight : x % 2 ^ 3 = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, bit]
    by_cases h : i < 3
    · interval_cases i <;> simp
    · simp [h]
  intro h
  have := (show Nat.Coprime 8 Ed25519.L by decide +kernel).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero eight) h
  exact absurd ((Nat.le_of_dvd pos this).trans_lt lt) (by decide +kernel)

/-- The nonce is the `r` of an Ed25519 signature on `h_string`. -/
theorem nonce_generation_RFC8032_eq (SK : Vector Byte 32) (h_string h h') :
    (ECVRF_nonce_generation_RFC8032 EDWARDS25519_SHA512 SK h_string h).val =
      Ed25519.nonce .Ed25519 SK h_string h' % Ed25519.L := by
  rw [ECVRF_nonce_generation_RFC8032, val_mod, ← Int.natCast_mod, Int.toNat_natCast, Ed25519.nonce]
  simp only [Ed25519.Scheme.H, Ed25519.Scheme.PH, Ed25519.Scheme.dom2, List.nil_append, EDWARDS25519_SHA512]

/-- Of the `2^256` hash values with a given second half, `8 q` are points. -/
theorem EDWARDS25519_half (t : Vector Byte 32) :
    Nat.card {s : Vector Byte 32 // (EDWARDS25519_SHA512.interpret_hash_value_as_a_point (s ++ t)).isSome} =
      8 * Ed25519.L ∧ 2 ^ 255 < 8 * Ed25519.L ∧ 8 * Ed25519.L < 2 ^ 255 + 2 ^ 128 := by
  have e (s : Vector Byte 32) : EDWARDS25519_SHA512.interpret_hash_value_as_a_point (s ++ t) =
      EDWARDS25519_SHA512.string_to_point s :=
    congrArg EDWARDS25519_SHA512.string_to_point ((toList_first ..).trans
      ((congrArg _ Vector.toList_append).trans (List.take_left' Vector.length_toList)))
  simp only [e]
  refine ⟨EDWARDS25519_SHA512.model.card_strings.trans (.trans ?_ order_edwards25519.2), by decide +kernel⟩
  exact Nat.card_congr (.subtypeUnivEquiv fun _ => EDWARDS25519_sizes.2.2.2.2.2.2 _)

/-! ## The points of small order -/

abbrev bad_y2 : ℕ := 2707385501144840649318225287225658788936804267575313519463743609750303402022

private theorem eight (P : edwards25519.Point) :
    (2 • P).1.2 = 0 ↔ P.1.2 = GF.ofNat p25519 bad_y2 ∨ P.1.2 = -GF.ofNat p25519 bad_y2 := by
  obtain ⟨⟨x, y⟩, hP⟩ := P
  rw [two_nsmul, Edwards.Point.val_add, Edwards.add, div_eq_zero_iff, or_iff_left (Edwards.den_ne hP hP).2,
    ← sq_eq_sq_iff_eq_or_eq_neg]
  have hb : Ed25519.d * GF.ofNat p25519 bad_y2 ^ 4 + 2 * GF.ofNat p25519 bad_y2 ^ 2 - 1 = 0 := by decide +kernel
  have ns : ¬IsSquare (-(GF.ofNat p25519 bad_y2 ^ 2 + 2 / Ed25519.d)) := GF.not_isSquare (by decide +kernel)
  have hd : Ed25519.d ≠ 0 := Edwards.d_ne
  generalize GF.ofNat p25519 bad_y2 = b at *
  change -1 * x ^ 2 + y ^ 2 = 1 + Ed25519.d * x ^ 2 * y ^ 2 at hP
  change y * y - -1 * x * x = 0 ↔ y ^ 2 = b ^ 2
  constructor <;> intro h
  · have : (y ^ 2 - b ^ 2) * (Ed25519.d * (y ^ 2 + b ^ 2) + 2) = 0 := by
      linear_combination hP - hb + (Ed25519.d * y ^ 2 + 1) * h
    refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right fun e => ns ⟨y, ?_⟩)
    field_simp; linear_combination -e
  · refine (mul_eq_zero_iff_right (Ed25519.den_ne y)).1 ?_
    linear_combination -hP + hb + (Ed25519.d * (y ^ 2 + b ^ 2) + 2) * h

/-- The order of a point with each of the five ordinates. -/
theorem small_order (P : edwards25519.Point) :
    (addOrderOf P = 1 ↔ P.1.2 = 1) ∧ (addOrderOf P = 2 ↔ P.1.2 = -1) ∧ (addOrderOf P = 4 ↔ P.1.2 = 0) ∧
    (addOrderOf P = 8 ↔ P.1.2 = GF.ofNat p25519 bad_y2 ∨ P.1.2 = -GF.ofNat p25519 bad_y2) := by
  have order (k) : addOrderOf P = 2 ^ (k + 1) ↔ 2 ^ k • P ≠ 0 ∧ 2 ^ (k + 1) • P = 0 :=
    ⟨fun e => by
      simp only [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, e, Nat.pow_dvd_pow_iff_le_right one_lt_two]; omega,
     fun h => addOrderOf_eq_prime_pow h.1 h.2⟩
  have zero (Q : edwards25519.Point) : Q = 0 ↔ Q.1.2 = 1 :=
    ⟨fun e => e ▸ rfl, fun e => Subtype.ext (Prod.ext ((Edwards.x_eq_zero Q.2).2 (.inl e)) e)⟩
  have two (Q : edwards25519.Point) : Q.1.1 = 0 ↔ Q.1.2 = 1 ∨ Q.1.2 = -1 := Edwards.x_eq_zero Q.2
  have four (Q : edwards25519.Point) : 2 • Q ≠ 0 ∧ 4 • Q = 0 ↔ Q.1.2 = 0 := by
    have : (0 : Ed25519.F) ≠ 1 ∧ (0 : Ed25519.F) ≠ -1 := by decide +kernel
    rw [Ne, Edwards.Point.two_nsmul_eq_zero, Edwards.Point.four_nsmul_eq_zero, mul_eq_zero, two]
    exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h ▸ not_or.2 this, .inr h⟩⟩
  have : (-1 : Ed25519.F) ≠ 1 := by decide +kernel
  refine ⟨AddMonoid.addOrderOf_eq_one_iff.trans (zero P), (order 0).trans ?_,
    (order 1).trans (four P), (order 2).trans ?_⟩
  · rw [pow_zero, one_nsmul, Ne, zero, zero_add, pow_one, Edwards.Point.two_nsmul_eq_zero, two]
    exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h ▸ this, .inr h⟩⟩
  · rw [← eight, ← four, ← mul_nsmul, ← mul_nsmul]; norm_num

theorem card_small_order : Nat.card {P : edwards25519.Point // 8 • P = 0} = 8 := by
  have : IsAddCyclic edwards25519.Point := isAddCyclic_of_addOrderOf_eq_card
      (edwards25519.base + edwards25519.eight) (by
    rw [(AddCommute.all ..).addOrderOf_add_eq_mul_addOrderOf_of_coprime
      (by rw [order_eight, order_edwards25519.1]; decide +kernel), order_eight, order_edwards25519.1,
      order_edwards25519.2, mul_comm]; rfl)
  exact (IsAddCyclic.card_nsmulAddMonoidHom_ker _ 8).trans (by rw [order_edwards25519.2]; decide +kernel)

/-- On any string, the list finds the ordinates of the points of small order, reduced or not. -/
theorem edwards25519.validate_string_iff (s : Vector Byte 32) : validate_string s ↔
    GF.ofNat p25519 (natOfBytesLE s % 2 ^ 255) ∉ [1, -1, 0, GF.ofNat p25519 bad_y2, -GF.ofNat p25519 bad_y2] := by
  have e : natOfBytesLE (s.set 31 (s[31] &&& 0x7F)) = natOfBytesLE s % 2 ^ 255 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_mod_two_pow, testBit_natOfBytesLE, Vector.getElem_set]
    obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < 8 ∧ i = 8 * q + j := ⟨i / 8, i % 8, by omega, by omega⟩
    simp only [show (8 * q + j) / 8 = q by omega, show (8 * q + j) % 8 = j by omega]
    obtain rfl | h | h : q = 31 ∨ q < 31 ∨ 31 < q := by omega
    · interval_cases j <;> simp
    · simp [h.ne', show q < 32 by omega]; omega
    · simp [show ¬q < 32 by omega]
  have m (a) : some (s.set 31 (s[31] &&& 127)) = EDWARDS25519_SHA512.int_to_string a 32 ↔
      natOfBytesLE s % 2 ^ 255 = a :=
    eq_comm.trans (EDWARDS25519_SHA512.model.int_to_string.trans (e ▸ .rfl))
  have lt := Nat.mod_lt (natOfBytesLE s) (Nat.two_pow_pos 255)
  have v : (1 : Ed25519.F).val = 1 ∧ (-1 : Ed25519.F).val = p25519 - 1 ∧ (0 : Ed25519.F).val = 0 ∧
      (GF.ofNat p25519 bad_y2).val = bad_y2 ∧ (-GF.ofNat p25519 bad_y2).val = p25519 - bad_y2 := by decide +kernel
  have ext (x y : GF p25519) : x = y ↔ x.val = y.val := ⟨congrArg _, GF.ext⟩
  simp only [validate_string, ite_eq_right_iff, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false, m,
    ext, v]
  rw [GF.val_ofNat]
  generalize natOfBytesLE s % 2 ^ 255 = n at *
  simp only [Ed25519.p, p25519, bad_y2, imp_false]; omega

/-- The two algorithms agree. -/
theorem edwards25519.validate_key_eq (Y : edwards25519.Point) :
    edwards25519.ECVRF_validate_key Y.1 = Rfc9381.ECVRF_validate_key EDWARDS25519_SHA512 Y.1 := by
  have lt : Y.1.2.val < 2 ^ 255 := Y.1.2.val_lt.trans (by decide +kernel)
  rw [Bool.eq_iff_iff, ECVRF_validate_key, validate_string_iff, Ed25519.nat_encode, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt lt, GF.ofNat_val]
  refine .trans ?_ (EDWARDS25519_SHA512.model.validate_key_iff Y).symm
  obtain ⟨h1, h2, h4, h8⟩ := small_order Y
  rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, show EDWARDS25519_SHA512.cofactor = 2 ^ 3 from rfl,
    Nat.dvd_prime_pow Nat.prime_two]
  simp only [List.mem_cons, List.not_mem_nil, or_false, ← h1, ← h2, ← h4, ← h8]
  refine not_congr ⟨?_, ?_⟩
  · rintro (e | e | e | e)
    exacts [⟨0, by omega, e⟩, ⟨1, by omega, e⟩, ⟨2, by omega, e⟩, ⟨3, by omega, e⟩]
  · rintro ⟨k, hk, e⟩; interval_cases k <;> simp [e]

end Standards.Rfc9381
