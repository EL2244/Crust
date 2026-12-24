import Theorems.Sec1.Specified
import Theorems.Sec1Second.Components

/-! The second text of SEC 1 agrees with the first. Each theorem has the name of the definition in the second text. -/
namespace Standards.Sec1Second.Agree
open Sp800186Second.Agree (loops)

/-! ## The terms of trinomials and pentanomials -/

private theorem terms {m : ℕ} {r : BitVec m} {l : List (Fin m)} (sorted : l.Pairwise (· < ·)) :
    (List.finRange m).filter (r[·]) = l ↔ ∀ i : Fin m, r[i] = true ↔ i ∈ l :=
  ⟨fun e i => by simp [← e], fun h => ((List.pairwise_lt_finRange m).filter _).eq_of_mem_iff sorted fun i => by simp [← h]⟩

private theorem power {m : ℕ} (k : ℕ) : (2 : BitVec m) ^ k = .twoPow m k := by
  induction k with
  | zero => exact BitVec.twoPow_zero.symm
  | succ k ih => rw [BitVec.pow_succ, ih]; exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_twoPow, pow_succ])

private theorem three {m k : ℕ} (h : 0 < k ∧ k < m) (i : Fin m) : (2 ^ k + 1 : BitVec m)[i] ↔ i.val = 0 ∨ i = k := by
  rw [power, BitVec.add_eq_or_of_and_eq_zero _ _ (by ext; simp; omega)]; simp; omega

private theorem five {m k1 k2 k3 : ℕ} (h : 0 < k1 ∧ k1 < k2 ∧ k2 < k3 ∧ k3 < m) (i : Fin m) :
    (2 ^ k3 + 2 ^ k2 + 2 ^ k1 + 1 : BitVec m)[i] ↔ i.val = 0 ∨ i = k1 ∨ i = k2 ∨ i = k3 := by
  rw [power, power, power, BitVec.add_eq_or_of_and_eq_zero (.twoPow m k3) _ (by ext; simp; omega),
    BitVec.add_eq_or_of_and_eq_zero _ (.twoPow m k1) (by ext; simp; omega),
    BitVec.add_eq_or_of_and_eq_zero _ _ (by ext; simp; omega)]
  simp; omega

variable {K : Fq} {T : Standards.Domain K} (H : Hash) (hH : H.B + H.L < hashmaxlen H)

/-! ## ECDSA -/

theorem messageInteger (M) :
    ECDSA.messageInteger (domain T) H M = (Sec1.hash (lower H hH) M).map (Sec1.deriveInteger T) := by
  simp only [ECDSA.messageInteger, hash H hH]
  cases Sec1.hash _ _
  · rfl
  refine congrArg (some ∘ natOfBytesBE) ((congrArg _ (bitsToOctets _)).trans
    (congrArg (fun E : Bits => (Sec1.bitsToOctets (whole E)).toList) ?_))
  simp only [octetsToBits]; rfl

theorem reduceX (R) : ECDSA.reduceX (domain T) (affine R) = GF.ofNat T.n (Sec1.elementToInteger R.1) :=
  congrArg (GF.ofNat T.n) (elementToInteger _)

private theorem eq_zero {n} [NeZero n] (x : ℕ) : GF.ofNat n x = 0 ↔ x % n = 0 :=
  ⟨fun h => (congrArg GF.val h).trans (Nat.zero_mod n), fun h => GF.ext (h.trans (Nat.zero_mod n).symm)⟩

private theorem ofNat_add_mul {n} [NeZero n] (e x d : ℕ) :
    GF.ofNat n e + .ofNat n x * .ofNat n d = .ofNat n (e + x % n * d) :=
  GF.ext (by simp [GF.val_add, GF.val_mul, GF.val_ofNat, Nat.add_mod, Nat.mul_mod])

private theorem ofNat_mul {n} [NeZero n] (x d : ℕ) : GF.ofNat n x * .ofNat n d = .ofNat n (x * d) :=
  GF.ext (by simp [GF.val_mul, GF.val_ofNat])

variable [Proper K] (hG : On T.toCurve (some T.G))
include hG

theorem sign (d M keys criteria i) :
    ECDSA.sign (domain T) H d M keys criteria i = Sec1.sign T (lower H hH) d M keys criteria i := by
  refine Option.map_id_apply.symm.trans ((loops _ _ (ECDSA.sign.partial_correctness _ _ _ _ _ _)
    (Sec1.sign.partial_correctness T (lower H hH) d M keys criteria)
    (fun i => ECDSA.sign.eq_1 ..) (fun i => Sec1.sign.eq_1 ..) (fun i => ?_) i).trans Option.map_id_apply)
  simp only [keyPair T hG, Sec1.generateKeyPair, messageInteger H hH]
  rcases T.mul _ _ with _ | ⟨x, y⟩
  · simp
  simp only [Option.map_some, reduceX, eq_zero, GF.val_ofNat]
  split
  · simp
  cases Sec1.hash _ _
  · simp
  simp only [Option.map_some, ofNat_add_mul]
  split <;> simp [*]

omit [Proper K] hG in
theorem verifyWith {R : GF T.n → GF T.n → _} {R' : ℕ → ℕ → Point K} (h : ∀ u₁ u₂, R u₁ u₂ = point (R' u₁.val u₂.val)) (M r s) :
    ECDSA.verifyWith (domain T) H R M r s = Sec1.verifyWith T (lower H hH) M r s R' := by
  simp only [ECDSA.verifyWith, Sec1.verifyWith, messageInteger H hH, h, and_assoc]
  split
  · rfl
  rename_i range
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (a := r) (by omega)
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le (a := s) (by omega)
  cases Sec1.hash _ _
  · rfl
  have e (x : ℕ) : (x : ℤ) mod T.n = GF.ofNat T.n x := rfl
  simp only [Option.map_some, Int.toNat_natCast, e]
  rcases R' _ _ with _ | ⟨x, y⟩
  · rfl
  simp only [Option.map_some, reduceX]
  refine congrArg pure (decide_eq_decide.2 ⟨fun h => ?_, fun h => GF.ext ?_⟩)
  · have := congrArg GF.val h
    rw [GF.val_ofNat, GF.val_ofNat, Nat.mod_eq_of_lt (a := r) (by omega)] at this; omega
  · rw [GF.val_ofNat, GF.val_ofNat, Nat.mod_eq_of_lt (a := r) (by omega)]; omega

theorem verify {Q} (hQ : On T.toCurve (some Q)) (M r s) :
    ECDSA.verify (domain T) H (affine Q) M r s = Sec1.verify T (lower H hH) Q M r s :=
  verifyWith H hH (fun _ _ => by rw [← add (hG.mul _) (hQ.mul _), ← mul hG, ← mul hQ]; rfl) M r s

theorem alternativeVerify (d M r s) :
    ECDSA.alternativeVerify (domain T) H d M r s = Sec1.verifyAlternative T (lower H hH) d M r s :=
  verifyWith H hH (fun _ _ => mul hG _) M r s

omit [Proper K] hG in
private theorem search {α β γ : Type} (φ : β → γ) (l : List α) (f : α → Option γ × Unit → Option (ForInStep (Option γ × Unit)))
    (g : α → Option (Option β) × Unit → Id (ForInStep (Option (Option β) × Unit)))
    (h : ∀ a, f a (none, ()) = some (.yield (none, ())) ∧ g a (none, ()) = .yield (none, ()) ∨
      ∃ x : Option β, f a (none, ()) = x.map (fun Q => .done (some (φ Q), ())) ∧ g a (none, ()) = .done (some x, ()))
    {k k'} (hk : k = (·.1)) (hk' : k' = (·.1.join)) :
    forIn l (none, ()) f >>= k = (forIn l (none, ()) g >>= k' : Id (Option β)).run.map φ := by
  subst hk hk'
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases h a with ⟨e, e'⟩ | ⟨x, e, e'⟩ <;> rw [List.forIn_cons, List.forIn_cons, e, e']
    exacts [ih, by cases x <;> rfl]

theorem recover {authentic authentic'} (h : ∀ Q, authentic (point Q) = authentic' Q) (M) (r s : Secret T.n) :
    ECDSA.recover (domain T) H authentic M r s = (Sec1.recover T (lower H hH) M r s authentic').map point := by
  have cand {R} (hR : On T.toCurve R) (k l e) : (curve T.toCurve).mul k ((curve T.toCurve).add ((curve T.toCurve).mul l (point R))
      (Curve.neg ((curve T.toCurve).mul e (some (affine T.G))))) = point (T.mul k (T.sub (T.mul l R) (T.mul e T.G))) := by
    rw [Standards.Curve.sub, ← mul ((hR.mul l).add (hG.mul e).neg), ← add (hR.mul l) (hG.mul e).neg, ← neg, ← mul hG, ← mul hR]; rfl
  have two : between 1 2 = [⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
  simp only [ECDSA.recover, Sec1.recover, two]
  simp only [between, List.forIn_map, Nat.zero_add, Nat.sub_zero]
  refine search point (List.finRange (T.h + 1)) _ _ (fun j => ?_) (funext fun ⟨s, _⟩ => by cases s <;> rfl)
    (funext fun ⟨s, _⟩ => by cases s <;> rfl)
  by_cases hx : r + j.val * T.n < 2 ^ (8 * Sec1.mlen K); swap
  · exact .inl ⟨dif_no (mlen K ▸ hx) .., dif_no hx ..⟩
  have same (x hx) : (Sec1Second.integerToOctets x (field K).mlen hx).toList =
    (Sec1.integerToOctets x _ (mlen K ▸ hx)).toList := by rw [integerToOctets]; cases K <;> rfl
  rw [dif_yes hx, dif_yes (mlen K ▸ hx)]
  simp only [same, octetsToPoint, List.singleton_append, messageInteger H hH]
  cases e : Sec1.octetsToPoint _ _
  · exact .inl ⟨rfl, rfl⟩
  have hR := hG.octetsToPoint e
  simp only [Option.map_some, mul hR, ne_eq, Option.map_eq_none_iff]
  split
  · exact .inl ⟨rfl, rfl⟩
  cases Sec1.hash _ _
  · exact .inr ⟨none, rfl, rfl⟩
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, List.forIn_cons, List.forIn_nil, cand hR, h]
  split
  · exact .inr ⟨some _, rfl, rfl⟩
  simp only [Option.pure_def, Option.bind_some, pure_bind, neg, cand hR.neg, h]
  split
  exacts [.inr ⟨some _, rfl, rfl⟩, .inl ⟨rfl, rfl⟩]

theorem selfSign (form : Bytes → ℕ × ℕ → Bytes) (I keys s i) :
    ECDSA.selfSign (domain T) H (fun I r s => form I (r, s)) I keys s i =
      (Sec1.selfSign T (lower H hH) I form keys s i).map (·.map fun (U, M) => (U.d, point U.Q, M)) := by
  refine Option.map_id_apply.symm.trans (loops _ _ (ECDSA.selfSign.partial_correctness _ _ _ _ _ _)
    (Sec1.selfSign.partial_correctness T (lower H hH) I form keys s)
    (fun i => ECDSA.selfSign.eq_1 ..) (fun i => Sec1.selfSign.eq_1 ..) (fun i => ?_) i)
  simp only [keyPair T hG, Sec1.generateKeyPair, messageInteger H hH]
  rcases T.mul _ _ with _ | ⟨x, y⟩
  · simp
  simp only [Option.map_some, reduceX, GF.val_ofNat]
  split
  · simp
  refine .inr ⟨_, _, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  cases Sec1.hash _ _
  · rfl
  have e (x : ℕ) : GF.ofNat T.n (x % T.n) = .ofNat T.n x := GF.ext (Nat.mod_mod ..)
  have inj (P Q : Point K) : point P = point Q ↔ P = Q := (Option.map_injective fun _ _ h =>
    Prod.ext (el_bijective.1 (congrArg Prod.fst h)) (el_bijective.1 (congrArg Prod.snd h))).eq_iff
  simp only [id, Option.map_some, Option.bind_eq_bind, Option.bind_some, ofNat_mul, e]
  generalize_proofs
  generalize (_⁻¹ * _ : GF T.n) = d at *
  rw [recover H hH hG (authentic' := (· = T.mul d.val T.G)) fun Q => by
    simp only [show (curve T.toCurve).mul d.val (some (affine T.G)) = _ from mul hG _, inj]]
  cases Sec1.recover ..
  · rfl
  have := d.val_lt
  simp only [Option.map_some, Option.bind_some]
  split
  · rw [dif_no (by omega)]; rfl
  · rw [dif_yes (by omega)]; rfl

/-! ## ECIES, key agreement and key transport -/

omit hG

/-- The scheme with the same options. -/
abbrev ecies (S : Sec1.ECIES K) : ECIES := ⟨S.KDF, mac S.MAC, enc S.ENC, S.cofactor, domain S.T, S.compress, S.backwards⟩

variable (S : Sec1.ECIES K)

omit [Proper K] in
theorem parseKeys (z : K) (l I) : (S.KDF (Sec1Second.elementToOctets _ (el z)) _ I).map (ecies S).parseKeys = S.keys z l I := by
  simp only [Sec1.ECIES.keys, elementToOctets]
  cases S.KDF _ _ _
  · rfl
  simp only [Option.map_some, ECIES.parseKeys, Option.bind_eq_bind, Option.bind_some]
  split <;> simp [Sec1.rightmost]

theorem encrypt (hG : On S.T.toCurve (some S.T.G)) {Q} (hQ : On S.T.toCurve (some Q)) (M I₁ I₂ k) :
    ((ecies S).encrypt (affine Q) M I₁ I₂ k).map (fun (R, EM, D) => (R, EM, D.toList)) = S.encrypt Q M I₁ I₂ k := by
  simp only [ECIES.encrypt, Sec1.ECIES.encrypt, keyPair _ hG, primitive _ _ hQ, pointToOctets, ← parseKeys,
    (encryption ..).1, (tagging _ _ _ []).1]
  cases Sec1.chosenDH ..
  · rfl
  simp [Option.map_bind, Option.bind_map]

omit [Proper K] in
theorem concatenate (R EM D) : (ecies S).concatenate (R, EM, D) = Sec1.ECIES.concatenate (R, EM, D.toList) := rfl

omit [Proper K] in
theorem parse (C) : (ecies S).parse C = S.parse C := by
  simp only [ECIES.parse, Sec1.ECIES.parse, mlen]
  congr 1; funext c
  have (l : ℕ) (h : l + S.MAC.maclen ≤ C.length) : C.length - (C.length - l) = l := by omega
  split; swap; split
  all_goals simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none]
  all_goals split <;> simp [Sec1.rightmost, List.take_of_length_le, *]
  all_goals omega

theorem decrypt (hG : On S.T.toCurve (some S.T.G)) (d C I₁ I₂) : (ecies S).decrypt d C I₁ I₂ = S.decrypt d C I₁ I₂ := by
  obtain ⟨R, EM, D⟩ := C
  simp only [ECIES.decrypt, Sec1.ECIES.decrypt, octetsToPoint]
  cases e : Sec1.octetsToPoint _ _
  · rfl
  have hR := hG.octetsToPoint e
  rename_i P
  have v : (point P).map (fun x => ((Sec1Second.elementToInteger _ x.1 : ℤ), (Sec1Second.elementToInteger _ x.2 : ℤ))) =
      P.val.map Sp800186Second.Agree.int := by cases P <;> simp [Point.val, elementToInteger, Sec1.elementToInteger]
  have back (a : K) : Sp800186.integerToFieldElement K (Fq.val a) = a :=
    Fq.val_injective (by cases K <;> exact Nat.mod_eq_of_lt (Fq.val_lt a))
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, v, partialValidation, validation _ hG]
  rcases P with _ | ⟨x, y⟩
  · cases S.cofactor <;> rfl
  have acc (valid) : accepted (K := K) valid (Point.val (some (x, y))) =
      if valid (Point.val (some (x, y))) then some (affine (x, y)) else none := by
    simp only [accepted, Sp800186Second.Agree.accepted, Point.val, Option.map_some, Option.filter]
    split <;> simp [*]
  have rest (c) : ((domain S.T).primitive c d (affine (x, y))).bind (fun z =>
      (S.KDF (Sec1Second.elementToOctets _ z) (S.ENC.enckeylen EM.length + S.MAC.mackeylen) I₁).bind fun K =>
        if ¬(mac S.MAC).checking ((ecies S).parseKeys K).2 (EM ++ I₂) D then
          none.bind fun _ : Unit => (enc S.ENC).decryption EM ((ecies S).parseKeys K).1
        else (enc S.ENC).decryption EM ((ecies S).parseKeys K).1) =
      (Sec1.chosenDH S.T c d (some (x, y))).bind fun z => (S.keys z EM.length I₁).bind fun k =>
        (guard (S.MAC.check k.2 (EM ++ I₂) D) : Option Unit).bind fun _ => S.ENC.decrypt EM k.1 := by
    simp only [primitive _ _ hR, ← parseKeys, (encryption ..).2, (tagging ..).2]
    cases Sec1.chosenDH ..
    · rfl
    simp only [Option.map_some, Option.bind_some, Option.bind_map, Function.comp_def]
    congr 1; funext k; split <;> simp_all [guard]
  simp only [acc]
  split <;> split <;> simp only [Option.bind_some, Option.bind_none, guard, *, ↓reduceIte] <;> first | rfl | exact rest _

theorem decryptOctets (hG : On S.T.toCurve (some S.T.G)) (d C I₁ I₂) :
    (ecies S).decryptOctets d C I₁ I₂ = (S.parse C).bind (S.decrypt d · I₁ I₂) := by
  simp only [ECIES.decryptOctets, parse, decrypt S hG]; rfl

theorem ECDH (KDF c) (d : Secret T.n) {Q} (hQ : On T.toCurve (some Q)) (n I) :
    ECDH.agree KDF c (domain T) d (affine Q) n I = Sec1.agreeDH T KDF c d Q I n := by
  simp only [ECDH.agree, Sec1.agreeDH, primitive _ _ hQ]
  cases Sec1.chosenDH .. <;> simp [elementToOctets]

theorem ECMQV (KDF) (d₁ d₂ : Secret T.n) (Q₁ Q₂) {V₁ V₂} (h₁ : On T.toCurve (some V₁)) (h₂ : On T.toCurve (some V₂)) (n I) :
    ECMQV.agree KDF (domain T) d₁ d₂ (affine Q₂) (affine V₁) (affine V₂) n I =
      Sec1.agreeMQV T KDF ⟨d₁, Q₁⟩ ⟨d₂, some Q₂⟩ V₁ V₂ I n := by
  simp only [ECMQV.agree, Sec1.agreeMQV, MQV d₁ d₂ Q₁ Q₂ h₁ h₂]
  cases Sec1.MQV .. <;> simp [elementToOctets]

omit [Proper K]

theorem transport (S : Sec1.WRAP) (agree C) :
    (wrap S).transport agree C = Sec1.wrapKey agree S C ∧ (wrap S).receive agree C = Sec1.unwrapKey agree S C := by
  simp only [WRAP.transport, WRAP.receive, Sec1.wrapKey, Sec1.unwrapKey, (wrapping ..).1, (wrapping ..).2, and_self]

/-! ## ASN.1

The second text builds a value from components. The first has a type for them, and `value` maps it to values. -/

namespace ASN1
open X690 Sec1.ASN1

theorem identifiers :
    [ASN1.ansi_X9_62, ASN1.id_fieldType, ASN1.prime_field, ASN1.characteristic_two_field, ASN1.id_characteristic_two_basis,
      ASN1.gnBasis, ASN1.tpBasis, ASN1.ppBasis, ASN1.sha_1, ASN1.id_sha, ASN1.id_sha224, ASN1.id_sha256,
      ASN1.id_sha384, ASN1.id_sha512, ASN1.id_publicKeyType, ASN1.id_ecPublicKey, ASN1.id_ecPublicKeyTypeRestricted,
      ASN1.secg_scheme, ASN1.id_ecPublicKeyTypeSupplemented, ASN1.id_ecSigType, ASN1.ecdsa_with_SHA1,
      ASN1.ecdsa_with_Recommended, ASN1.ecdsa_with_Specified, ASN1.ecdsa_with_Sha224, ASN1.ecdsa_with_Sha256,
      ASN1.ecdsa_with_Sha384, ASN1.ecdsa_with_Sha512, ASN1.x9_63_scheme, ASN1.dhSinglePass_stdDH_sha1kdf,
      ASN1.dhSinglePass_cofactorDH_sha1kdf, ASN1.mqvSinglePass_sha1kdf, ASN1.mqvFull_sha1kdf, ASN1.dhSinglePass_cofactorDH_recommendedKDF,
      ASN1.dhSinglePass_cofactorDH_specifiedKDF, ASN1.ecdh, ASN1.dhSinglePass_stdDH_sha256kdf_scheme,
      ASN1.dhSinglePass_stdDH_sha384kdf_scheme, ASN1.dhSinglePass_stdDH_sha224kdf_scheme, ASN1.dhSinglePass_stdDH_sha512kdf_scheme,
      ASN1.dhSinglePass_cofactorDH_sha256kdf_scheme, ASN1.dhSinglePass_cofactorDH_sha384kdf_scheme,
      ASN1.dhSinglePass_cofactorDH_sha224kdf_scheme, ASN1.dhSinglePass_cofactorDH_sha512kdf_scheme,
      ASN1.mqvSinglePass_recommendedKDF, ASN1.mqvSinglePass_specifiedKDF, ASN1.mqvFull_recommendedKDF,
      ASN1.mqvFull_specifiedKDF, ASN1.ecmqv, ASN1.mqvSinglePass_sha256kdf_scheme, ASN1.mqvSinglePass_sha384kdf_scheme,
      ASN1.mqvSinglePass_sha224kdf_scheme, ASN1.mqvSinglePass_sha512kdf_scheme, ASN1.mqvFull_sha256kdf_scheme,
      ASN1.mqvFull_sha384kdf_scheme, ASN1.mqvFull_sha224kdf_scheme, ASN1.mqvFull_sha512kdf_scheme,
      ASN1.x9_63_kdf, ASN1.nist_concatenation_kdf, ASN1.tls_kdf, ASN1.ikev2_kdf, ASN1.ecies_recommendedParameters,
      ASN1.ecies_specifiedParameters, ASN1.xor_in_ecies, ASN1.tdes_cbc_in_ecies, ASN1.aes128_cbc_in_ecies,
      ASN1.aes192_cbc_in_ecies, ASN1.aes256_cbc_in_ecies, ASN1.aes128_ctr_in_ecies, ASN1.aes192_ctr_in_ecies,
      ASN1.aes256_ctr_in_ecies, ASN1.hmac_full_ecies, ASN1.hmac_half_ecies, ASN1.cmac_aes128_ecies,
      ASN1.cmac_aes192_ecies, ASN1.cmac_aes256_ecies, ASN1.ecwkt_recommendedParameters, ASN1.ecwkt_specifiedParameters,
      ASN1.aes128_key_wrap, ASN1.aes192_key_wrap, ASN1.aes256_key_wrap] =
    [ansi_X9_62, id_fieldType, prime_field, characteristic_two_field, id_characteristic_two_basis,
      gnBasis, tpBasis, ppBasis, sha_1, id_sha, id_sha224, id_sha256, id_sha384, id_sha512, id_publicKeyType,
      id_ecPublicKey, id_ecPublicKeyTypeRestricted, secg_scheme, id_ecPublicKeyTypeSupplemented, id_ecSigType,
      ecdsa_with_SHA1, ecdsa_with_Recommended, ecdsa_with_Specified, ecdsa_with_Sha224, ecdsa_with_Sha256,
      ecdsa_with_Sha384, ecdsa_with_Sha512, x9_63_scheme, dhSinglePass_stdDH_sha1kdf, dhSinglePass_cofactorDH_sha1kdf,
      mqvSinglePass_sha1kdf, mqvFull_sha1kdf, dhSinglePass_cofactorDH_recommendedKDF, dhSinglePass_cofactorDH_specifiedKDF,
      ecdh, dhSinglePass_stdDH_sha256kdf_scheme, dhSinglePass_stdDH_sha384kdf_scheme, dhSinglePass_stdDH_sha224kdf_scheme,
      dhSinglePass_stdDH_sha512kdf_scheme, dhSinglePass_cofactorDH_sha256kdf_scheme, dhSinglePass_cofactorDH_sha384kdf_scheme,
      dhSinglePass_cofactorDH_sha224kdf_scheme, dhSinglePass_cofactorDH_sha512kdf_scheme, mqvSinglePass_recommendedKDF,
      mqvSinglePass_specifiedKDF, mqvFull_recommendedKDF, mqvFull_specifiedKDF, ecmqv, mqvSinglePass_sha256kdf_scheme,
      mqvSinglePass_sha384kdf_scheme, mqvSinglePass_sha224kdf_scheme, mqvSinglePass_sha512kdf_scheme,
      mqvFull_sha256kdf_scheme, mqvFull_sha384kdf_scheme, mqvFull_sha224kdf_scheme, mqvFull_sha512kdf_scheme,
      x9_63_kdf, nist_concatenation_kdf, tls_kdf, ikev2_kdf, ecies_recommendedParameters, ecies_specifiedParameters,
      xor_in_ecies, tdes_cbc_in_ecies, aes128_cbc_in_ecies, aes192_cbc_in_ecies, aes256_cbc_in_ecies,
      aes128_ctr_in_ecies, aes192_ctr_in_ecies, aes256_ctr_in_ecies, hmac_full_ecies, hmac_half_ecies,
      cmac_aes128_ecies, cmac_aes192_ecies, cmac_aes256_ecies, ecwkt_recommendedParameters, ecwkt_specifiedParameters,
      aes128_key_wrap, aes192_key_wrap, aes256_key_wrap] := rfl

theorem optional : Sec1Second.ASN1.optional = Sec1.ASN1.optional := rfl

theorem AlgorithmIdentifier (A : Rfc8017.AlgorithmIdentifier) :
    Sec1Second.ASN1.AlgorithmIdentifier A.algorithm A.parameters = value A := rfl

/-- The second text gives a value exactly where the first has one that identifies the field. -/
theorem FieldID (K : Fq) (v) : Sec1Second.ASN1.FieldID (field K) = some v ↔
    ∃ F : Sec1.ASN1.FieldID, F.field = some K ∧ value F = v := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases K with p | ⟨m, r, odd⟩
    · exact ⟨.prime p, FieldID.field_prime.2 rfl, Option.some.inj h⟩
    simp only [field, Sec1Second.ASN1.FieldID, ASN1.Characteristic_two] at h
    have sorted := (List.pairwise_lt_finRange m).filter (r[·])
    split at h <;> cases h <;> rename_i e <;> rw [e] at sorted <;> replace e := (terms sorted).1 e <;>
      simp [Fin.lt_def, -Fin.val_fin_lt] at sorted
    · rename_i k
      have h : 0 < k.val ∧ k.val < m := by omega
      refine ⟨.characteristicTwo m (.tp k), .trans (dif_yes ⟨odd, h⟩ ..) ?_, rfl⟩
      congr 2; ext i hi
      exact Bool.eq_iff_iff.2 ((three h ⟨i, hi⟩).trans ((e ⟨i, hi⟩).trans (by simp [Fin.ext_iff])).symm)
    · rename_i k1 k2 k3
      have h : 0 < k1.val ∧ k1.val < k2 ∧ k2.val < k3 ∧ k3.val < m := by omega
      refine ⟨.characteristicTwo m (.pp k1 k2 k3), .trans (dif_yes ⟨odd, h⟩ ..) ?_, rfl⟩
      congr 2; ext i hi
      exact Bool.eq_iff_iff.2 ((five h ⟨i, hi⟩).trans ((e ⟨i, hi⟩).trans (by simp [Fin.ext_iff])).symm)
  · rintro ⟨F, e, rfl⟩
    revert e
    fun_cases Sec1.ASN1.FieldID.field F <;> rintro ⟨⟩
    · rfl
    · rename_i m k h
      have e := (terms (m := m) (l := [⟨0, by omega⟩, ⟨k, by omega⟩]) (by simp [h])).2
        fun i => by simpa only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] using three h.2 i
      simp only [field, Sec1Second.ASN1.FieldID, ASN1.Characteristic_two]; rw [e]; rfl
    · rename_i m k1 k2 k3 h
      have e := (terms (m := m) (l := [⟨0, by omega⟩, ⟨k1, by omega⟩, ⟨k2, by omega⟩, ⟨k3, by omega⟩]) (by simp; omega)).2
        fun i => by simpa only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] using five h.2 i
      simp only [field, Sec1Second.ASN1.FieldID, ASN1.Characteristic_two]; rw [e]; rfl

/-- Each polynomial of Table 1 has a value. -/
theorem FieldID_table1 : ∀ x ∈ Sec1.table1, (Sec1Second.ASN1.Characteristic_two (.ofNat x.1 x.2)).isSome := by
  decide +kernel

theorem FieldElement (a : K) : Sec1Second.ASN1.FieldElement _ (el a) = value (Sec1.ASN1.FieldElement a) :=
  congrArg Value.octetString (elementToOctets a)

theorem Curve (E : Standards.Curve K) (seed) : Sec1Second.ASN1.Curve (curve E) seed =
    value (⟨Sec1.ASN1.FieldElement E.a, Sec1.ASN1.FieldElement E.b, seed⟩ : Sec1.ASN1.Curve) := by
  simp only [Sec1Second.ASN1.Curve, FieldElement]; rfl

theorem ECPoint [Proper K] (c) (P : Point K) : Sec1Second.ASN1.ECPoint _ c (point P) = value (Sec1.ASN1.ECPoint c P) :=
  congrArg Value.octetString (pointToOctets c P)

theorem SpecifiedECDomain [Proper K] (version : ℕ) (c seed) (cofactor : Bool) (hash : Option Rfc8017.AlgorithmIdentifier) (h)
    (F : Sec1.ASN1.FieldID) (hF : F.field = some K) :
    Sec1Second.ASN1.SpecifiedECDomain version (domain T) c seed cofactor (hash.map value) h =
      some (value (⟨version, F, ⟨Sec1.ASN1.FieldElement T.a, Sec1.ASN1.FieldElement T.b, seed⟩, Sec1.ASN1.ECPoint c (some T.G), T.n,
        if cofactor then some T.h else none, hash, Or.imp (by omega) (And.imp_left (by omega)) h⟩ :
          Sec1.ASN1.SpecifiedECDomain)) := by
  have := ECPoint c (some T.G)
  simp only [Sec1Second.ASN1.SpecifiedECDomain, (FieldID K _).2 ⟨F, hF, rfl⟩, Curve, Option.map_some] at this ⊢
  rw [this]; cases cofactor <;> rfl

/-- The second text takes each version and seed that the first takes, and fails exactly where the field has no `FieldID`. -/
theorem SpecifiedECDomain_isSome (version : ℕ) (c cofactor hash) (D : Sec1.ASN1.SpecifiedECDomain) (e : D.version = version) :
    (Sec1Second.ASN1.SpecifiedECDomain version (domain T) c D.curve.seed cofactor hash
      (D.constraint.imp (by omega) (.imp_left (by omega)))).isSome ↔ ∃ F : Sec1.ASN1.FieldID, F.field = some K := by
  have : (∃ F : Sec1.ASN1.FieldID, F.field = some K) ↔ ∃ v, Sec1Second.ASN1.FieldID (field K) = some v := by simp [FieldID]
  rw [this, Sec1Second.ASN1.SpecifiedECDomain, show Sec1Second.ASN1.FieldID (domain T).K = Sec1Second.ASN1.FieldID (field K) from rfl]
  cases Sec1Second.ASN1.FieldID (field K) <;> simp

def parameters : Sec1.ASN1.ECDomainParameters → Sec1Second.ASN1.ECDomainParameters
  | .specified D => .specified (value D)
  | .named id => .named id
  | .implicitCA => .implicitCA

theorem ECDomainParameters (D) : (parameters D).value = value D := by cases D <;> rfl

theorem subjectPublicKey [Proper K] (c) (Q : Point K) : Sec1Second.ASN1.subjectPublicKey _ c (point Q) =
    value (Sec1.ASN1.subjectPublicKey (Sec1.ASN1.ECPoint c Q)) := by
  rw [Sec1Second.ASN1.subjectPublicKey, pointToOctets, octetsToBits]; rfl

theorem SubjectPublicKeyInfo [Proper K] (id v c) (Q : Point K) : Sec1Second.ASN1.SubjectPublicKeyInfo id v _ c (point Q) =
    value (⟨⟨id, some v⟩, Sec1.ASN1.subjectPublicKey (Sec1.ASN1.ECPoint c Q), rfl⟩ : Sec1.ASN1.SubjectPublicKeyInfo) := by
  rw [Sec1Second.ASN1.SubjectPublicKeyInfo, subjectPublicKey]; rfl

theorem ECPKRestrictions (R : Sec1.ASN1.ECPKRestrictions) :
    Sec1Second.ASN1.ECPKRestrictions (parameters R.ecDomain) (R.eccAlgorithms.map value) = value R := by
  rw [Sec1Second.ASN1.ECPKRestrictions, ECDomainParameters]; rfl

def supplements : Sec1.ASN1.ECCSupplements → Sec1Second.ASN1.ECCSupplements
  | .namedMultiples id points => .namedMultiples id (points.map value)
  | .specifiedMultiples l => .specifiedMultiples (l.map fun (k, P) => (k, value P))

theorem ECCSupplements (S) : (supplements S).value = value S := by
  cases S
  exacts [rfl, congrArg (Value.tagged 1 ∘ .sequence) List.map_map]

theorem ECPKSupplements (R : Sec1.ASN1.ECPKSupplements) : Sec1Second.ASN1.ECPKSupplements (parameters R.ecDomain)
    (R.eccAlgorithms.map value) (supplements R.eccSupplements) = value R := by
  rw [Sec1Second.ASN1.ECPKSupplements, ECDomainParameters, ECCSupplements]; rfl

theorem ECPrivateKey (d : Secret T.n) (D : Option Sec1.ASN1.ECDomainParameters) (Q : Option Bits) :
    Sec1Second.ASN1.ECPrivateKey T.n d (D.map parameters) (Q.map value) =
      value (⟨privateKey T d, D, Q⟩ : Sec1.ASN1.ECPrivateKey) := by
  simp only [Sec1Second.ASN1.ECPrivateKey, integerToOctets, Option.map_map, Function.comp_def, ECDomainParameters]; rfl

theorem schemes (P : ECIESParameters) (W : ECWKTParameters) (C : ECIES_Ciphertext_Value) (I : ASN1SharedInfo) :
    ASN1.ECIESParameters (P.kdf.map value) (P.sym.map value) (P.mac.map value) = value P ∧
    ASN1.ECWKTParameters (W.kdf.map value) (W.wrap.map value) = value W ∧
    ASN1.ECIES_Ciphertext_Value C.ephemeralPublicKey C.symmetricCiphertext C.macTag = value C ∧
    ASN1.ASN1SharedInfo (value I.keyInfo) I.entityUInfo I.entityVInfo I.suppPubInfo I.suppPrivInfo = value I :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem signatures (S : ECDSA_Sig_Value) (r : Bytes) (s : ℤ) :
    ASN1.ECDSA_Sig_Value S.r S.s S.a (S.y.map value) = value S ∧
    (ASN1.ECDSA_Signature.two_ints_plus (value S)).value = value (ECDSA_Signature.two_ints_plus S) ∧
    (ASN1.ECDSA_Signature.point_int (ASN1.ECDSA_Full_R (value r) s)).value = value (ECDSA_Signature.point_int r s) :=
  ⟨rfl, rfl, rfl⟩

theorem SEC1_PDU (a b c d e) :
    [ASN1.SEC1_PDU.privateKey (value a), .spki (value b), .ecdsa (value c), .ecies (value d), .sharedinfo (value e)].map
      (·.value) = [Sec1.ASN1.SEC1_PDU.privateKey a, .spki b, .ecdsa c, .ecies d, .sharedinfo e].map value := rfl

end ASN1

end Standards.Sec1Second.Agree
