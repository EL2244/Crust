import Agree.Fips186.Keys
import Agree.Rfc6979
import Agree.Rfc8017
import Agree.Rfc8032.Ed25519
import Agree.Rfc8032.Ed448
import Agree.Sec1
import Theorems.Fips186

/-! FIPS 186-5, B.2, 5.4, A.2, A.3.3, 6.4 and 7. The outside signature schemes, except EdDSA, take the hash value of
the message. Their curves are those over prime fields with the cofactor 1. -/
namespace Agree.Fips186
open Standards Standards.Fips186
open VG hiding Byte
open Agree.Curve (point)
open Agree.Sp800186 (domain six add mul)

/-! ## B.2 Conversions -/

/-- All strings of whole bytes. -/
theorem bitStringToInteger_eq (X : Bytes) :
    Spec.Weierstrass.ofBytes X = bitStringToInteger (bitsOfBytesMsb X) ∧
    Spec.Rsa.os2ip X = bitStringToInteger (bitsOfBytesMsb X) :=
  ⟨Sp800186.bitStringToInteger_eq X, (Rfc8017.os2ip X).trans (natOfBitsMsb_bitsOfBytesMsb X).symm⟩

/-- All numbers that fit. -/
theorem integerToOctetString_eq (x L : ℕ) (h) : Spec.Weierstrass.toBytes L x = (integerToOctetString x L h).toList ∧
    Spec.Rsa.i2osp x L = (integerToOctetString x L h).toList :=
  ⟨by rw [Curve.toBytes, integerToOctetString, BitVec.ofNatLT_eq_ofNat],
    Rfc8017.i2osp (integerToOctetString_eq_I2OSP h).1⟩

variable {C : Spec.Weierstrass.Curve}

theorem nBits : Spec.Ecdsa.nBits C = len C.n := Rfc6979.nBits C

/-- All strings of whole bytes. They differ if and only if the leftmost bits are `n`, which step 3 of B.2.4 does not
reduce. -/
theorem bitStringToOctetString_eq_iff (X : Bytes) :
    Spec.Ecdsa.Rfc6979.bits2octets C X = (bitStringToOctetString (bitsOfBytesMsb X) C.n).toList ↔
      Spec.Ecdsa.hashToInt C X ≠ C.n := by
  rw [Rfc6979.bits2octets_eq, eq_comm]
  refine Vector.toList_inj.trans ((Standards.Fips186.bitStringToOctetString_eq_iff ..).trans ?_)
  rw [← bits2int_eq, ← Rfc6979.bits2int_eq]; rfl

/-! ## 5.4 PKCS #1 -/

section
open Standards.Rfc8017 Agree.Rfc8017
variable {H' G'} {H : HashFunction} {G} {nB eB pB qB dPB dQB qInvB M : Bytes} {P : PublicKey} {K : SecondForm}
  {sLen : ℕ}

/-- Their hash functions are those of 2.3. They have no XOF in this place. -/
theorem same_rsa : Same Spec.Mgf1.sha224 SHA224.bytes ∧ Same Spec.Mgf1.sha256 SHA256.bytes ∧
    Same Spec.Mgf1.sha384 SHA384.bytes ∧ Same Spec.Mgf1.sha512 SHA512.bytes ∧
    Same Spec.Mgf1.sha512_224 SHA512_224.bytes ∧ Same Spec.Mgf1.sha512_256 SHA512_256.bytes ∧
    Same Spec.Mgf1.sha3_224 SHA3_224.bytes ∧ Same Spec.Mgf1.sha3_256 SHA3_256.bytes ∧
    Same Spec.Mgf1.sha3_384 SHA3_384.bytes ∧ Same Spec.Mgf1.sha3_512 SHA3_512.bytes := by
  simp only [SHA3_224, SHA3_256, SHA3_384, SHA3_512, HashFunction.bytes_ofFips202]
  exact ⟨same_sha224, same_sha256, same_sha384, same_sha512, same_sha512_224, same_sha512_256,
    ⟨rfl, fun m _ => Fips202.sha3_224 m⟩, ⟨rfl, fun m _ => Fips202.sha3_256 m⟩, ⟨rfl, fun m _ => Fips202.sha3_384 m⟩,
    ⟨rfl, fun m _ => Fips202.sha3_512 m⟩⟩

section
variable (hH : Same H' H.bytes) (hG : Same G' G) (hM : M.length < H.bytes.max) (large : 1028 < G.max)
include hH hG large

/-- Every key that theirs takes, message within the limit of `H`, and salt of at most the length of the hash value, with
MGF1. -/
theorem pss_sign (h : Private nB eB pB qB dPB dQB qInvB P K) (salt : Vector Byte sLen) (hs) :
    Matches P K (Spec.RsaPss.sign H' G' nB eB pB qB dPB dQB qInvB (H.bytes M hM).toList salt.toList)
      ((Fips186.RSASSA_PSS_SIGN H (MGF1 G) sLen (.second K) M (some salt) hs).map (·.toList)) :=
  Rfc8017.pss_sign hH hG hM large h salt _

/-- The same with every signature and length of the salt. Theirs does not limit the salt. -/
theorem pss_verify (h : Public nB eB P) (S : Bytes) (hs) : Fips186.RSASSA_PSS_VERIFY H (MGF1 G) sLen P M S hs ↔
    Spec.RsaPss.verify H' G' nB eB (H.bytes M hM).toList S (some sLen) ∧ sLen ≤ H.L := by
  rw [Fips186.RSASSA_PSS_VERIFY_iff, Rfc8017.pss_verify hH hG hM large h S hs]

end

/-- Every key that theirs takes, name of a hash function, and signature. Theirs is the second way of item (h), and asks
for the eight octets of padding of RFC 8017. -/
theorem recover {name} (hH : H.L = name.len) (h : Public nB eB P) (S D : Bytes) :
    Spec.RsaPkcs1Sig.recover nB eB name S = some D ↔ S.length = k P.n ∧
      ∃ EM ∈ (RSAVP1 P (OS2IP S)).bind (I2OSP · (k P.n)),
        recoveredHash H extractAfterPadding (oid name) EM.toList = some D ∧
          ∀ n ∈ expectedLength H (oid name), n + 11 ≤ k P.n := by
  simp only [Spec.RsaPkcs1Sig.recover, publicOpChecked h, h.length, RSAVP1_eq, Option.ite_none_right_eq_some,
    Option.mem_def]
  refine and_congr_right fun _ => ?_
  cases (RSAEP ..).bind _ <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, false_and, exists_false,
    Option.some.injEq, exists_eq_left']
  rename_i EM
  have len := expectedLength_eq H (digest := .replicate H.L 0) (by simp) (digestInfo name (by simp [hH]))
  simp only [recoveredHash_eq_some, len, Option.bind_eq_bind, Option.bind_some, extractAfterPadding_eq_some,
    Option.some.injEq, forall_eq', Spec.RsaPkcs1Sig.digestInfo, List.length_append, List.length_replicate, hH]
  constructor
  · intro e
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e
    obtain ⟨j, hj, e'⟩ := unpad_iff.1 ‹_›
    obtain ⟨⟨l, a⟩, rfl⟩ := e
    have := congrArg List.length e'
    refine ⟨⟨by simp [l], _, ⟨l, j, e'⟩, ?_⟩, by simp [l] at this; omega⟩
    rw [digestInfo name (by simp [l]), Spec.RsaPkcs1Sig.digestInfo, ← a, List.length_take_of_le (by omega),
      List.take_append_drop]
  · rintro ⟨⟨l, T, ⟨l', j, e⟩, e'⟩, hk⟩
    cases (digestInfo name l).symm.trans e'
    have := congrArg List.length e
    simp [unpad_iff.2 ⟨j, by simp [l'] at this; omega, e⟩, Spec.RsaPkcs1Sig.digestInfo, l]

end

/-! ## A.2 Key pairs -/

/-- The six curves meet the hypotheses below. P-192 is too short for A.2 and A.3. -/
theorem lengths : six.map (len ·.n) = [192, 224, 256, 384, 521, 256] := by decide +kernel

/-- All curves and all keys in range. -/
theorem publicKey (d : Interval (domain C).n) :
    (Spec.EcKey.publicKey C d).map point = some ((domain C).mul d (domain C).G) := Sec1.publicKey d

/-- All curves, strings and `t`. Theirs begins with the private key. -/
theorem keyPairExtraBits_eq {l} (t : ℕ) (X : Vector Bool l) (h) (d : Interval (domain C).n) (Q) :
    keyPairExtraBits (domain C) t (some X) h = some (d, point Q) ↔ 224 ≤ len C.n ∧
      (∃ h, modularReduction X C.n (1 / 2 ^ t) h = some d) ∧ Spec.EcKey.publicKey C d = some Q := by
  rw [keyPairExtraBits_eq_some, ← (Option.map_injective Sp800186.point_injective).eq_iff, publicKey]
  simp [eq_comm (a := point Q), Standards.Sec1.generateKeyPair]; rfl

/-- All curves with `len(n) ≥ 224` and all strings. Their range check is step 4 of A.4.2. -/
theorem keyPairRejection_eq (h : 224 ≤ len C.n) (X : Vector Bool (len (domain C).n)) :
    (keyPairRejection (domain C) (some X)).map (Prod.map (·.val) id) =
      (Spec.EcKey.publicKey C (bitStringToInteger X + 1)).map fun Q => (bitStringToInteger X + 1, point Q) := by
  by_cases c : 1 ≤ bitStringToInteger X + 1 ∧ bitStringToInteger X + 1 ≤ (domain C).n - 1
  · rw [(keyPairRejection_eq_some (d := ⟨_, c⟩)).2 ⟨secretRejection_eq_some.2 ⟨h, X, rfl, rfl⟩, rfl⟩]
    exact (congrArg (Option.map (_, ·)) (publicKey ⟨_, c⟩)).symm.trans (Option.map_map ..)
  · rw [(Sec1.range c 0 0 []).1, Option.map_none, Option.map_eq_none_iff, Option.eq_none_iff_forall_ne_some]
    rintro ⟨d, _⟩ e
    obtain ⟨-, _, ⟨⟩, e⟩ := secretRejection_eq_some.1 (keyPairRejection_eq_some.1 e).1
    exact c (e ▸ d.2)

/-! ## 6.4 ECDSA -/

/-- All hash values, for `n` not a power of two. -/
theorem hashToInt (hn : ¬∃ k, C.n = 2 ^ k) (H : Bytes) :
    Spec.Ecdsa.hashToInt C H = ECDSA.sign.e C.n (bitsOfBytesMsb H) ∧
    Spec.Ecdsa.hashToInt C H = ECDSA.verify.e C.n (bitsOfBytesMsb H) := by
  obtain ⟨a, b⟩ := ECDSA.e_eq hn (bitsOfBytesMsb H)
  rw [a, b, and_self]; exact Rfc6979.bits2int_eq C H

section
variable [GF.OddPrime C.n]

private theorem not_pow : ¬∃ k, C.n = 2 ^ k := by
  rintro ⟨k, e⟩
  have ⟨hp, h⟩ : GF.OddPrime C.n := inferInstance
  rw [e] at hp h; rw [hp.eq_one_of_pow] at h; omega

omit [GF.OddPrime C.n] in
private theorem mul_base (k : ℕ) :
    (domain C).mul k (domain C).G = point (Spec.Weierstrass.mul k (Spec.Weierstrass.G C)) :=
  (mul k (Spec.Weierstrass.G C)).symm

/-- B.1: all numbers in range, for a prime `n`. -/
theorem inverse_order (k : Interval (domain C).n) :
    some (Spec.Weierstrass.pow (Fin.ofNat C.n k) (C.n - 2)).val = inverse k (domain C).n := by
  have : 1 ≤ k.val ∧ k.val ≤ C.n - 1 := k.2
  have e := congrArg GF.val (mul_inv_cancel₀ (Standards.Rfc6979.divisor_ne_zero (q := C.n) k))
  rw [GF.val_mul, GF.val_ofNat, Nat.mod_mul_mod] at e
  exact (inverse_eq_some.2 ⟨by omega, by omega, Fin.isLt _, (congrArg (fun x : GF C.n => k.val * x.val % C.n)
    (Curve.pow (GF.ofNat ..) _)).trans (e.trans (Nat.mod_eq_of_lt (show 1 < C.n by omega)))⟩).symm

/-- All curves with a prime `n`, and all `d`, `e` and `k`. Theirs has no value where step 11 of 6.4.1 applies. -/
theorem signWith (d : Interval (domain C).n) (e : ℕ) (k : Interval (domain C).n) : Spec.Ecdsa.signWith C d e k =
    (ECDSA.sign.pair (domain C) d e k).filter fun σ => ¬(σ.1 = 0 ∨ σ.2 = 0) := by
  have : 1 ≤ d.val ∧ d.val ≤ C.n - 1 := d.2
  have : 1 ≤ k.val ∧ k.val ≤ C.n - 1 := k.2
  simp only [Spec.Ecdsa.signWith, ECDSA.sign.pair, ← inverse_order]
  rw [if_yes (by omega), mul_base]
  cases Spec.Weierstrass.mul .. with
  | infinity => rfl
  | affine x =>
    have (a b : ℕ) : a * (e + b % C.n * d) % C.n = a * (e + b * d) % C.n := by simp [Nat.mul_mod, Nat.add_mod]
    simp [this, point, Option.filter, Fin.ext_iff, Fin.val_mul, Fin.val_add, Fq.val, GF.val,
      Standards.Sp800186.fieldElementToInteger, show (domain C).n = C.n from rfl]
    grind

variable (Hash : HashFunction) (M : Bits) (h : M.length < 2 ^ Hash.B)

/-- The hash value in octets, as an integer of theirs. -/
abbrev e (C : Spec.Weierstrass.Curve) : ℕ := Spec.Ecdsa.hashToInt C (bytesOfBitsMsb (Hash.Hash M h)).toList

/-- All curves with a prime `n`, pairs of coordinates, hash functions, bit strings and natural numbers `r`, `s`. -/
theorem verifyWith (Q) (r s : ℕ) :
    Spec.Ecdsa.verifyWith C Q (e Hash M h C) r s = ECDSA.verify (domain C) Hash M r s (point Q) h := by
  have := NeZero.pos C.n
  have n : (domain C).n = C.n := rfl
  simp only [Spec.Ecdsa.verifyWith, ECDSA.verify, Id.run, pure, e, (hashToInt not_pow _).2,
    bitsOfBytesMsb_bytesOfBitsMsb]
  by_cases c : 1 ≤ r ∧ r < C.n ∧ 1 ≤ s ∧ s < C.n
  swap
  · rw [if_no c, if_yes (by omega)]
  have m (a b : ℕ) : (((a : ℤ) * b) mod (domain C).n).val = a % C.n * b % C.n := by
    have := coe_mod (a * b) C.n; rw [Nat.mod_mul_mod]; exact_mod_cast this
  rw [if_yes c, if_no (by omega), Int.toNat_natCast, ← inverse_order ⟨s, by omega⟩]
  dsimp only
  rw [mul_base, ← mul, ← add]
  simp only [m, n, Fin.val_mul, Fin.val_ofNat]
  cases Spec.Weierstrass.add .. with
  | infinity => rfl
  | affine x => exact (Bool.beq_eq_decide_eq ..).trans (decide_eq_decide.2 (eq_comm.trans Nat.cast_inj.symm))

end

section
variable [GF.OddPrime C.p] [(domain C).Valid] (Hash : HashFunction) (M : Bits) (h : M.length < 2 ^ Hash.B)

instance : GF.OddPrime C.n := inferInstanceAs (GF.OddPrime (domain C).n)

section
variable (len : C.len = Standards.Sec1.mlen (.prime C.p))
include len

/-- Valid parameters, and all strings for the key and the signature. Theirs decodes and validates the key, and reads
`s` from all octets after the first `len`. -/
theorem verify_eq (K S : Bytes) : Spec.Ecdsa.verify C K (e Hash M h C) S =
    (K.length = 2 * C.len + 1 && (Sec1.validated (domain C) K).any fun Q => ECDSA.verify (domain C) Hash M
      (natOfBytesBE (S.take C.len)) (natOfBytesBE (S.drop C.len)) Q h) := by
  have e := Sec1.decodePublicKey_valid len K
  rw [Spec.Ecdsa.verify]
  cases k : Spec.EcKey.decodePublicKey C K <;> rw [k] at e <;> split at e
  · simp [← e]
  · simp [‹¬K.length = _›]
  · simp [← e, ‹K.length = _›, verifyWith, Curve.ofBytes]
  · cases e

/-- All pairs of coordinates and all pairs of numbers that fit, each in their encoding. -/
theorem verify_encode (Q) {r s : ℕ} (hr : r < 256 ^ C.len) (hs : s < 256 ^ C.len) :
    Spec.Ecdsa.verify C (Spec.EcKey.encodePoint Q) (e Hash M h C) (Spec.Ecdsa.encode C (r, s)) =
      (Standards.Sp800186.fullValidation (domain C) (Point.val (K := .prime C.p) (point Q)) &&
        ECDSA.verify (domain C) Hash M r s (point Q) h) := by
  have back {x} (hx) : Spec.Weierstrass.ofBytes (integerToOctetString x C.len hx).toList = x :=
    (Curve.ofBytes _).trans (integerToOctetString_eq_I2OSP hx).2
  rw [Spec.Ecdsa.verify, Sec1.decodePublicKey_encodePoint len, Spec.Ecdsa.encode, (integerToOctetString_eq _ _ hr).1,
    (integerToOctetString_eq _ _ hs).1, List.take_left' (by simp), List.drop_left' (by simp), back, back,
    Standards.Sec1.validatePublicKey_eq]
  cases Standards.Sp800186.fullValidation .. <;> simp [verifyWith]

end

variable (d : Interval (domain C).n)

/-- Valid parameters, and all keys, numbers `e` and draws. Theirs is one turn of the loop. -/
theorem sign_turn (e : ℕ) (k : ℕ → Interval (domain C).n) (i : ℕ) : ECDSA.sign.repeat (domain C) d e k i =
    (Spec.Ecdsa.signWith C d e (k i)).elim (ECDSA.sign.repeat (domain C) d e k (i + 1)) (some ∘ some) := by
  have : (ECDSA.sign.pair (domain C) d e (k i)).isSome := by
    have := congrArg Option.isSome (ECDSA.sign.pair_eq (domain C) (d := d) (k := k i) [])
    simpa [ECDSA.sign.pair, Option.isSome_bind] using this
  obtain ⟨⟨r, s⟩, e'⟩ := Option.isSome_iff_exists.1 this
  rw [ECDSA.sign.repeat, signWith, e']
  by_cases c : r = 0 ∨ s = 0 <;> simp only [c, Option.filter] <;> rfl

/-- Our loop ends if and only if theirs has a value for some draw, and gives the first such value. -/
theorem sign_eq_some_iff (k : ℕ → Interval (domain C).n) (σ) : ECDSA.sign (domain C) Hash M d k h = some σ ↔
    σ ≠ none ∧ ∃ n, Spec.Ecdsa.signWith C d (e Hash M h C) (k n) = σ ∧
      ∀ j < n, Spec.Ecdsa.signWith C d (e Hash M h C) (k j) = none := by
  have key (k) := Rfc6979.signWith C d k (Hash.Hash M h)
  rw [← bitsOfBytesMsb_bytesOfBitsMsb (Hash.Hash M h), ← Rfc6979.bits2int_eq, bitsOfBytesMsb_bytesOfBitsMsb] at key
  simp only [ECDSA.sign, ECDSA.sign.repeat_eq, ECDSA.sign.pair_eq, Option.map_eq_some_iff,
    Standards.Rfc6979.select_eq_some, zero_add,
    show ∀ k : Interval (domain C).n, Spec.Ecdsa.signWith C d (e Hash M h C) k = _ from key]
  constructor
  · rintro ⟨_, ⟨n, rfl, s, no⟩, rfl⟩
    exact ⟨nofun, n, if_yes s .., fun j hj => if_no (no j hj) ..⟩
  · rintro ⟨s, n, rfl, no⟩
    have s := (ite_ne_right_iff.1 s).1
    exact ⟨_, ⟨n, rfl, s, fun j hj c => nomatch (if_yes c ..).symm.trans (no j hj)⟩, (if_yes s ..).symm⟩

omit h [GF.OddPrime C.p] [(domain C).Valid] in
/-- Their hash functions for HMAC are those of 2.3. -/
theorem same_hmac : Rfc2104.Same Spec.Hmac.sha224 SHA224.bytes ∧ Rfc2104.Same Spec.Hmac.sha256 SHA256.bytes ∧
    Rfc2104.Same Spec.Hmac.sha384 SHA384.bytes ∧ Rfc2104.Same Spec.Hmac.sha512 SHA512.bytes ∧
    Rfc2104.Same Spec.Hmac.sha512_224 SHA512_224.bytes ∧ Rfc2104.Same Spec.Hmac.sha512_256 SHA512_256.bytes :=
  open Rfc2104 in ⟨same_sha224, same_sha256, same_sha384, same_sha512, same_sha512_224, same_sha512_256⟩

omit h in
/-- Valid parameters, all keys, hash functions that agree and bit strings, except that the leftmost bits of the hash
value are not `n`. Each signature of ours is theirs under some bound. Where step 11 of 6.4.1 outputs failure, theirs
goes on to the next candidate. -/
theorem signDeterministic_eq {G} (same : Rfc2104.Same G Hash.bytes) (h) (ne : e Hash M h.1 C ≠ C.n) (σ : ℕ × ℕ) :
    ECDSA.signDeterministic (domain C) Hash M d h = some (some σ) ↔
      (∃ tries, (Spec.Ecdsa.Rfc6979.sign C G Hash.L tries d (bytesOfBitsMsb (Hash.Hash M h.1)).toList).1 = some σ) ∧
      ECDSA.signDeterministic (domain C) Hash M d h ≠ some none := by
  open Standards.Rfc6979 in
  have theirs : (∃ tries, (Spec.Ecdsa.Rfc6979.sign C G Hash.L tries d (bytesOfBitsMsb (Hash.Hash M h.1)).toList).1 =
      some σ) ↔ ∃ k, kOfHash Hash.bytes (suitable (ECDSA.rfc6979 (domain C)).r d (Hash.Hash M h.1)) d (Hash.Hash M h.1)
        h.2 = some k ∧ (pair (ECDSA.rfc6979 (domain C)).r d (Hash.Hash M h.1) k).map GF.val GF.val = σ := by
    have a := @Rfc6979.sign_some C _ _ same d (bytesOfBitsMsb (Hash.Hash M h.1)).toList h.2
    have b := Rfc6979.sign_none C same d (bytesOfBitsMsb (Hash.Hash M h.1)).toList h.2
    rw [bitsOfBytesMsb_bytesOfBitsMsb] at a b
    cases e : kOfHash Hash.bytes _ d _ h.2 with
    | none => simp [show ∀ t, Spec.Ecdsa.Rfc6979.sign C G Hash.L t .. = _ from b e]
    | some k =>
      obtain ⟨n, e⟩ := a e
      simp only [show ∀ t, Spec.Ecdsa.Rfc6979.sign C G Hash.L t .. = _ from e, Option.some.injEq, exists_eq_left']
      exact ⟨fun ⟨t, ht⟩ => by split at ht <;> cases ht; rfl, fun e' => ⟨n + 1, by rw [if_no (by omega), ← e']; rfl⟩⟩
  have ne : bits2int (domain C).n (Hash.Hash M h.1) ≠ (domain C).n := by
    rw [← bitsOfBytesMsb_bytesOfBitsMsb (Hash.Hash M h.1)]; exact (Rfc6979.bits2int_eq C _).symm.trans_ne ne
  simp only [theirs, ECDSA.signDeterministic_eq, secretDeterministic_eq _ _ _ _ ne, ECDSA.sign.pair_eq,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, ne_eq, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_exists, not_and, not_not, kOfHash, Standards.Rfc6979.generate, search_eq_some]
  constructor
  · rintro ⟨k, ⟨i, c, -, first⟩, s, rfl⟩
    refine ⟨⟨k, ⟨i, c, s, fun j hj a _ => first j hj a trivial⟩, rfl⟩, ?_⟩
    rintro k' ⟨i', c', -, first'⟩
    obtain rfl : i = i' := le_antisymm (not_lt.1 fun l => first _ l (c' ▸ k'.2) trivial)
      (not_lt.1 fun l => first' _ l (c ▸ k.2) trivial)
    rwa [show k' = k from Subtype.ext (c'.symm.trans c)]
  · rintro ⟨⟨k, ⟨i, c, s, first⟩, rfl⟩, all⟩
    refine ⟨k, ⟨i, c, trivial, fun j hj => ?_⟩, s, rfl⟩
    induction j using Nat.strong_induction_on with
    | _ j ih => exact fun a _ => first j hj a (all ⟨_, a⟩ ⟨j, rfl, trivial, fun l hl => ih l hl (by omega)⟩)

end

/-! ## 7 EdDSA -/

section
open EdDSA
variable (M : Bytes) (c : Standards.Rfc8032.Context)

/-- All private keys. -/
theorem eddsa_publicKey : (∀ d, Spec.Ed25519.publicKey d.toList = (Ed25519.publicKey d).toList) ∧
    ∀ d, Spec.Ed448.publicKey d.toList = (Ed448.publicKey d).toList := by
  simp only [publicKey_Ed25519, publicKey_Ed448]
  exact ⟨Rfc8032.ed25519_publicKey, Rfc8032.ed448_publicKey⟩

/-- All key pairs, and messages within the limit that RFC 8032 has in the library, here and in the next two. -/
theorem ed25519_sign (d) (h : M.length + 353 < 2 ^ 125) :
    Spec.Ed25519.sign d.toList M = (Ed25519.sign M d (Ed25519.publicKey d) c fun _ => by omega).toList := by
  rw [sign_Ed25519]; exact Rfc8032.ed25519_sign d M h

/-- All key pairs, contexts and messages. -/
theorem ed448_sign (d) (h) : Spec.Ed448.sign d.toList c M = (Ed448.sign M d (Ed448.publicKey d) c h).toList := by
  rw [sign_Ed448]; exact Rfc8032.ed448_sign ..

/-- All signatures, and keys in the subgroup of the base point: the equation without the factor 8. -/
theorem ed25519_verify_plain {Q : Standards.Rfc7748.edwards25519.Point} (hQ : Ed25519.D.n • Q = 0) (σ)
    (h : M.length + 353 < 2 ^ 125) :
    Spec.Ed25519.verify (Ed25519.encode Q.1).toList M σ.toList =
      Ed25519.verify .plain M σ (Ed25519.encode Q.1) c (fun _ => by omega) := by
  rw [verify_Ed25519, encode_Ed25519]; exact Rfc8032.ed25519_verify_plain M σ h hQ

/-- All keys and signatures: what theirs accepts meets the equation with the factor 8. -/
theorem ed25519_verify_multiplied (Q σ) (h : M.length + 353 < 2 ^ 125) (v : Spec.Ed25519.verify Q.toList M σ.toList) :
    Ed25519.verify .multiplied M σ Q c (fun _ => by omega) := by
  rw [verify_Ed25519]; exact Rfc8032.ed25519_verify_multiplied Q M σ h v

/-- All keys, contexts, messages and signatures: the equation with the factor 4. -/
theorem ed448_verify (Q σ h) : Spec.Ed448.verify Q.toList c M σ.toList = Ed448.verify .multiplied M σ Q c h := by
  rw [verify_Ed448]; exact Rfc8032.ed448_verify ..

end

end Agree.Fips186
