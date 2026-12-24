import Theorems.X690
import Theorems.Fips186.Numbers
import Theorems.Rfc8017

/-! 5.4: the constraints on the signature schemes of RFC 8017. -/
namespace Standards.Fips186
open Rfc8017
variable (H : HashFunction) {MGF : MGF} {sLen : ℕ} {P : PublicKey} {K : PrivateKey} {M S : Bytes}

/-- 5.4 (g): if the verification of RFC 8017 succeeds, the actual length of the salt is the expected one. -/
theorem actualSaltLength_of_verify {h} (v : Rfc8017.RSASSA_PSS_VERIFY H.bytes MGF sLen P M S h) :
    recoveredDB H MGF P S >>= actualSaltLength = some sLen := by
  simp only [Rfc8017.RSASSA_PSS_VERIFY, Id.run, pure] at v
  split at v <;> try contradiction
  split at v <;> try contradiction
  split at v <;> try contradiction
  rename_i m hm _ EM hEM
  simp only [EMSA_PSS_VERIFY, Id.run, Id, Rfc8017.ite_false, Rfc8017.dite_false, pure, not_not, ne_eq] at v
  obtain ⟨hM, hem, -, -, v⟩ := v
  split at v <;> simp only [Rfc8017.ite_false, not_or, not_not, decide_eq_true_eq, reduceCtorEq] at v
  rename_i dbMask hmask
  obtain ⟨⟨hPS, h01⟩, -⟩ := v
  simp only [recoveredDB, hm, hEM, Option.bind_eq_bind, Option.bind_some,
    dif_no (show ¬ceilDiv (modBits P.n - 1) 8 < H.L + 2 by omega), hmask, pure]
  generalize_proofs at *
  generalize clearLeft _ (_ ^^^ dbMask) _ = DB at *
  have eDB := split_at (j := ceilDiv (modBits P.n - 1) 8 - H.L - sLen - 2) h01
  rw [← toList_first _ _ (by bound), hPS, Vector.toList_replicate] at eDB
  rw [← eDB]
  simp [actualSaltLength]
  omega

/-- 5.4 (g): the verifier accepts what RFC 8017 accepts, for salts up to the length of the hash value. -/
theorem RSASSA_PSS_VERIFY_iff {h} : RSASSA_PSS_VERIFY H MGF sLen P M S h ↔
    Rfc8017.RSASSA_PSS_VERIFY H.bytes MGF sLen P M S h ∧ sLen ≤ H.L := by
  simp only [RSASSA_PSS_VERIFY, decide_eq_true_eq]
  exact and_congr_right fun v => by simp [actualSaltLength_of_verify H v]

/-- 5.4: a string is accepted if and only if some salt gives it as the signature. -/
theorem RSASSA_PSS_VERIFY_iff_sign (hK : Rfc8017.KeyPair P K) (h) : RSASSA_PSS_VERIFY H MGF sLen P M S (by bound) ↔
    ∃ salt, (RSASSA_PSS_SIGN H MGF sLen K M salt h).map (·.toList) = some S := by
  rw [RSASSA_PSS_VERIFY_iff, and_iff_left h.1, Rfc8017.RSASSA_PSS_VERIFY_iff hK]; rfl

/-- 5.4.1: the alternative functions take every seed and length. -/
theorem MGF_SHAKE (X : Bytes) (n : ℕ) :
    (MGF_SHAKE128 X n).map (bitsOfBytesLsb ·) = some (Fips202.SHAKE128 (bitsOfBytesLsb X) (8 * n)).toList ∧
    (MGF_SHAKE256 X n).map (bitsOfBytesLsb ·) = some (Fips202.SHAKE256 (bitsOfBytesLsb X) (8 * n)).toList := by
  simp [MGF_SHAKE128, MGF_SHAKE256, bitsOfBytesLsb_bytesOfBitsLsb]

variable {id : X690.OID} {EM digest : Bytes}

/-- 5.4 (h): either way yields the digest of a `DigestInfo` with the expected identifier and lengths. -/
theorem recoveredHash_eq_some {extract} : recoveredHash H extract id EM = some digest ↔ digest.length = H.L ∧
    ∃ T, expectedLength H id >>= (extract · EM) = some T ∧ X690.encode (DigestInfo.mk ⟨id,
    some .null⟩ digest) = some T := by
  simp only [recoveredHash, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some, ne_eq, not_not,
    Option.some.injEq, X690.decode_iff]
  constructor
  · rintro ⟨n, e, T, e', ⟨_, _⟩, d, rfl, l, rfl⟩
    exact ⟨l, T, ⟨n, e, e'⟩, d⟩
  · rintro ⟨l, T, ⟨n, e, e'⟩, d⟩
    exact ⟨n, e, T, e', _, d, rfl, l, rfl⟩

theorem extractRightmost_eq_some {n} {T : Bytes} : extractRightmost n EM = some T ↔ T.length = n ∧ T <:+ EM := by
  simp only [extractRightmost, Option.ite_none_right_eq_some, Option.some.injEq]
  refine ⟨by rintro ⟨h, rfl⟩; exact ⟨by simp; omega, List.drop_suffix ..⟩, ?_⟩
  rintro ⟨rfl, X, rfl⟩; simp

theorem extractAfterPadding_eq_some {n} {T : Bytes} : extractAfterPadding n EM = some T ↔
    T.length = n ∧ ∃ j, EM = [0x00, 0x01] ++ .replicate j 0xff ++ [0x00] ++ T := by
  unfold extractAfterPadding
  constructor
  · intro e
    split at e <;> try contradiction
    split at e <;> try contradiction
    rename_i rest _ _ e'
    obtain ⟨l, rfl⟩ : _ ∧ _ = T := by simpa using e
    refine ⟨l, (rest.takeWhile (· = 0xff)).length, ?_⟩
    rw [← List.eq_replicate_of_mem fun b hb => by simpa using List.all_eq_true.1 (List.all_takeWhile ..) b hb]
    simp [← e']
  · rintro ⟨rfl, j, rfl⟩
    simp

/-- 5.4 (h): the expected length does not depend on the hash value. -/
theorem expectedLength_eq {T : Bytes} (l : digest.length = H.L)
    (e : X690.encode (DigestInfo.mk ⟨id, some .null⟩ digest) = some T) : expectedLength H id = some T.length := by
  have (X : Bytes) : (X690.encode (DigestInfo.mk ⟨id, some .null⟩ X)).map (·.length) =
      (X690.encode (DigestInfo.mk ⟨id, some .null⟩ (.replicate X.length 0))).map (·.length) := by
    simp [X690.encode, X690.Syntax.value, X690.Value.encode, X690.Value.contents, X690.encodeAll, X690.encoding,
      Option.map_bind, Option.bind_assoc]
  rw [expectedLength, ← l, ← this, e]; rfl

/-- 5.4 (h), footnote 7: the second way, followed by a comparison of hash values, accepts the encoded message of
RFC 8017, 9.2, and no other, given the eight octets of padding that RFC 8017 asks for. -/
theorem recoveredHash_afterPadding {k} {EM : Vector Byte k} : EMSA_PKCS1_v1_5_ENCODE H.bytes id M k = some EM ↔
    ∃ h, recoveredHash H extractAfterPadding id EM = some (H.bytes M h).toList ∧ ∀ n ∈ expectedLength H id,
    n + 11 ≤ k := by
  simp only [EMSA_PKCS1_v1_5_ENCODE_eq_some, recoveredHash_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    extractAfterPadding_eq_some]
  refine exists_congr fun h => ⟨?_, ?_⟩
  · rintro ⟨T, j, e, hj, e'⟩
    have l := expectedLength_eq H (by simp) e
    have := congrArg List.length e'
    exact ⟨⟨by simp, T, ⟨_, l, rfl, j, e'⟩, e⟩, by simp [l] at *; omega⟩
  · rintro ⟨⟨-, T, ⟨_, l, rfl, j, e'⟩, e⟩, hk⟩
    have := congrArg List.length e'
    exact ⟨T, j, e, by simp [l] at *; omega, e'⟩

/-- 5.4 (h): the first way does not look at what precedes `DigestInfo`. -/
theorem recoveredHash_rightmost : recoveredHash H extractRightmost id EM = some digest ↔ digest.length = H.L ∧
    ∃ T, X690.encode (DigestInfo.mk ⟨id, some .null⟩ digest) = some T ∧ T <:+ EM := by
  simp only [recoveredHash_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, extractRightmost_eq_some]
  exact and_congr_right fun l => exists_congr fun T =>
    ⟨fun ⟨⟨_, _, _, s⟩, e⟩ => ⟨e, s⟩, fun ⟨e, s⟩ => ⟨⟨_, expectedLength_eq H l e, rfl, s⟩, e⟩⟩

end Standards.Fips186
