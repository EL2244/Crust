import Standards.Rfc5480
import Theorems.Pkix
import Theorems.Sec1.Conversions
import Theorems.Sp800186.Primes

/-! What RFC 5480 asserts, and its agreement with SEC 1. -/
namespace Standards.Rfc5480
open X690 Pkix Sec1

instance : Lawful ECParameters := ⟨fun ⟨_⟩ => rfl⟩
instance : Lawful DSAPublicKey := ⟨fun _ => rfl⟩
instance : Lawful DSS_Parms := ⟨fun _ => rfl⟩
instance : Lawful ValidationParms := ⟨fun _ => rfl⟩
instance : Lawful DSA_Sig_Value := ⟨fun _ => rfl⟩
instance : Lawful DomainParameters := ⟨fun D => by
  obtain ⟨_, _, _, j, V⟩ := D
  have (j : Int) : (ofValue (.integer j) : Option ValidationParms) = none := rfl
  have (V : ValidationParms) := ofValue_value V
  cases j <;> cases V <;> simp_all [value, Syntax.guess]⟩

theorem decode_iff_encode (X : Bytes) :
    (∀ a : ECParameters, decode X = some a ↔ encode a = some X) ∧
    (∀ a : DSAPublicKey, decode X = some a ↔ encode a = some X) ∧
    (∀ a : DSS_Parms, decode X = some a ↔ encode a = some X) ∧
    (∀ a : DomainParameters, decode X = some a ↔ encode a = some X) ∧
    (∀ a : ECDSA_Sig_Value, decode X = some a ↔ encode a = some X) :=
  ⟨fun _ => decode_eq_some, fun _ => decode_eq_some, fun _ => decode_eq_some, fun _ => decode_eq_some,
    fun _ => decode_eq_some⟩

theorem publicKey_eq_some {I : SubjectPublicKeyInfo} {P : PublicKey} :
    publicKey I = some P ↔ P.subjectPublicKeyInfo = I := by
  constructor
  · simp only [publicKey, bind, pure, Option.bind_eq_some_iff, ofValue_eq_some, octets_eq_some]
    rintro ⟨a, ha, v, hv, p, rfl, key, hk, h⟩
    split at h <;> cases h
    obtain ⟨⟨_, _⟩, _⟩ := I
    have := List.find?_some ha
    simp_all [PublicKey.subjectPublicKeyInfo]
  · rintro rfl
    obtain ⟨a, p, key, h⟩ := P
    obtain ⟨z, hz, e⟩ := octets_div key
    simp only [publicKey, PublicKey.subjectPublicKeyInfo, hz, bind, Option.bind_some, ofValue_value, e, dif_yes h]
    cases a <;> rfl

theorem decode_publicKey_iff (X : Bytes) (P : PublicKey) :
    decode X >>= publicKey = some P ↔ encode P.subjectPublicKeyInfo = some X := by
  simp [Option.bind_eq_some_iff, publicKey_eq_some, decode_eq_some]

/-- 2.1.1: the parameters are present, and name a curve. -/
theorem publicKey_parameters {I P} (h : publicKey I = some P) : ∃ id, I.algorithm.parameters = some (.oid id) := by
  obtain ⟨_, ⟨id⟩, _⟩ := P
  exact ⟨id, publicKey_eq_some.1 h ▸ rfl⟩

theorem namedCurves_nodup : (namedCurves.map (·.1)).Nodup := by decide +kernel

/-- 2.2: the first octet excludes the point at infinity. -/
theorem point_ne_infinity {P : PublicKey} {K T Q} (h : P.point = some ⟨K, T, Q⟩) : Q ≠ none := by
  obtain ⟨_, ⟨id⟩, X, hX⟩ := P
  simp only [PublicKey.point, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨K, T⟩, -, Q, hQ, ⟨⟩⟩ := h
  rintro rfl
  unfold octetsToPoint at hQ
  repeat' split at hQ
  · simp_all
  all_goals simp [Option.bind_eq_some_iff] at hQ

private theorem valid {id K T} (h : namedCurves.lookup id = some ⟨K, T⟩) : K.Valid := by
  have : ∀ x ∈ namedCurves, x.2.1.Valid := by
    simp only [namedCurves, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> infer_instance
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  exact this (id, ⟨K, T⟩) (by simp [e])

/-- 2.2: both forms of a point on a named curve are keys, and give the point. -/
theorem point_pointToOctets {id K T} (h : namedCurves.lookup id = some ⟨K, T⟩) (a : Algorithm) (compress : Bool)
    {Q : K × K} (hQ : T.OnCurve (some Q)) :
    ∃ form, (PublicKey.mk a (.namedCurve id) ⟨pointToOctets compress (some Q), form⟩).point = some ⟨K, T, some Q⟩ := by
  have := valid h
  refine ⟨by unfold pointToOctets; grind, ?_⟩
  simp [PublicKey.point, h, octetsToPoint_pointToOctets _ _ hQ]

theorem point_onCurve {P : PublicKey} {K T Q} (h : P.point = some ⟨K, T, Q⟩) : T.OnCurve Q := by
  obtain ⟨_, ⟨id⟩, X, hX⟩ := P
  simp only [PublicKey.point, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨K, T⟩, h, Q, hQ, ⟨⟩⟩ := h
  have := valid h
  exact octetsToPoint_onCurve _ hQ

/-- 3: the update concerns the restricted algorithms only, and of them one bit. -/
theorem Rfc8813.keyUsage_iff (a : Algorithm) (cA : Bool) (u : KeyUsage) :
    (keyUsage a cA u ↔ Rfc5480.keyUsage a cA u ∧ ¬u.has dataEncipherment) ∧
    (keyUsage .ecPublicKey cA u ↔ Rfc5480.keyUsage .ecPublicKey cA u) := by
  revert u; rw [KeyUsage.forall]; cases a <;> decide +revert +kernel

/-- 4: the first table. The key size is the length of the order of the base point, each named curve stands in one row,
and keys and digests have at least twice as many bits as the security. -/
theorem strengths : (∀ row ∈ comparable, row.least = 2 * row.security ∧
      (∀ id ∈ row.curves, (namedCurves.lookup id).any fun T =>
        row.least ≤ T.2.n.log2 + 1 ∧ row.greatest.all (T.2.n.log2 + 1 ≤ ·)) ∧
      row.digests = ([Rfc8017.id_sha1, Rfc8017.id_sha224, Rfc8017.id_sha256, Rfc8017.id_sha384, Rfc8017.id_sha512].filter
        fun id => (Rfc8017.OAEP_PSSDigestAlgorithms.lookup id).any fun H => 2 * row.security ≤ 8 * H.L)) ∧
    (comparable.flatMap (·.curves)).Perm (namedCurves.map (·.1)) := by decide +kernel

/-- 4: the choices are among those of the first table. The key sizes are exact, except in the last row. -/
theorem choices_comparable : ∀ c ∈ choices, (∃ row ∈ comparable, row.security = c.1 ∧ c.2.2.1 ∈ row.digests ∧
    c.2.2.2 ∈ row.curves) ∧
    (namedCurves.lookup c.2.2.2).any fun T => T.2.n.log2 + 1 = if c.1 = 256 then 521 else c.2.1 := by decide +kernel

/-! ## Agreement with SEC 1 -/

theorem identifiers_eq_SEC1 : [id_ecPublicKey, id_ecDH, id_ecMQV, ecdsa_with_SHA1, ecdsa_with_SHA224, ecdsa_with_SHA256,
      ecdsa_with_SHA384, ecdsa_with_SHA512] =
    [ASN1.id_ecPublicKey, ASN1.ecdh, ASN1.ecmqv, ASN1.ecdsa_with_SHA1, ASN1.ecdsa_with_Sha224, ASN1.ecdsa_with_Sha256,
      ASN1.ecdsa_with_Sha384, ASN1.ecdsa_with_Sha512] := rfl

/-- A: SEC 1 gives these five algorithms optional parameters of the type NULL, which are refused here. -/
theorem parameters_ne_SEC1 : ∀ id ∈ [ecdsa_with_SHA1, ecdsa_with_SHA224, ecdsa_with_SHA256, ecdsa_with_SHA384,
    ecdsa_with_SHA512], (ASN1.ECDSAAlgorithmSet.lookup id matches some .NULL) ∧ ¬parametersAllowed ⟨id, some .null⟩ := by
  decide +kernel

theorem ECParameters.value_eq_SEC1 (id : OID) : value (namedCurve id) = value (ASN1.ECDomainParameters.named id) := rfl

theorem ECDSA_Sig_Value.value_eq_SEC1 (S : ECDSA_Sig_Value) :
    value S = value ({r := S.r, s := S.s} : ASN1.ECDSA_Sig_Value) := rfl

theorem mapping_eq_SEC1 (X : Bytes) : bitsOfBytesMsb X = ASN1.subjectPublicKey X :=
  List.ext_getElem (by simp [ASN1.subjectPublicKey]) fun i _ _ => by
    simp [ASN1.subjectPublicKey, octetsToBits, getElem_bitsOfBytesMsb]

theorem value_eq_SEC1 (P : PublicKey) : value P.subjectPublicKeyInfo = value (ASN1.SubjectPublicKeyInfo.mk
    ⟨P.algorithm.id, value P.parameters⟩ (ASN1.subjectPublicKey P.key) rfl) := mapping_eq_SEC1 P.key ▸ rfl

end Standards.Rfc5480
