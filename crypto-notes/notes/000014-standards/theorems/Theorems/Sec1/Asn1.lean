import Standards.Rfc8017.Lemmas
import Standards.Sec1

/-! Appendix C: each type is read back from its value, so `X690.decode_iff` applies to it. -/
namespace Standards.Sec1.ASN1
open X690
open Rfc8017 (AlgorithmIdentifier)

instance bytes.lawful : Lawful Bytes := ⟨fun _ => rfl⟩
instance bits.lawful : Lawful Bits := ⟨fun _ => rfl⟩
instance int.lawful : Lawful Int := ⟨fun _ => rfl⟩

@[simp] theorem ofSequence_sequenceOf {α : Type} [Syntax α] [Lawful α] (l : List α) : ofSequence (sequenceOf l) = some l := by
  have : (l.map value).mapM ofValue = some l := by induction l <;> simp [*]
  exact this

@[simp] theorem find_optional (m n : Fin 31) (v : Option Value) (l : List Value) :
    find n (optional m v ++ l) = if m = n then v.or (find n l) else find n l := by
  cases v <;> simp [find, optional, List.findSome?_cons] <;> split <;> simp_all

@[simp] private theorem find_optional' (m n : Fin 31) (v : Option Value) :
    find n (optional m v) = if m = n then v else none := by
  simpa [find] using find_optional m n v []

@[simp] private theorem mapM_map {α : Type} [Syntax α] [Lawful α] (a : Option α) : (a.map value).mapM ofValue = some a := by
  cases a <;> simp

instance FieldID.lawful : Lawful FieldID := ⟨by rintro (_ | ⟨_, _ | _ | _⟩) <;> rfl⟩
instance Curve.lawful : Lawful Curve := ⟨by rintro ⟨_, _, _ | _⟩ <;> (unfold Curve.syntax; simp)⟩

instance SpecifiedECDomain.lawful : Lawful SpecifiedECDomain := ⟨by
  have (i : Int) : (ofValue (value i) : Option AlgorithmIdentifier) = none := rfl
  have (a : AlgorithmIdentifier) : (ofValue (value a) : Option Int) = none := rfl
  rintro ⟨v, _, _, _, _, _ | _, _ | _, h⟩ <;>
    (unfold SpecifiedECDomain.syntax; simp [show value v = .integer v from rfl, *])⟩

instance ECDomainParameters.lawful : Lawful ECDomainParameters := ⟨by
  rintro (D | _ | _)
  · exact congrArg (ECDomainParameters.specified <$> ·) (ofValue_value D)
  all_goals rfl⟩

instance SubjectPublicKeyInfo.lawful : Lawful SubjectPublicKeyInfo :=
  ⟨fun ⟨_, _, h⟩ => by unfold SubjectPublicKeyInfo.syntax; simp [h]⟩
instance ECPKRestrictions.lawful : Lawful ECPKRestrictions := ⟨fun _ => by unfold ECPKRestrictions.syntax; simp⟩
instance multiple.lawful : Lawful (Int × Bytes) := ⟨fun _ => by unfold multiple; simp⟩
instance ECCSupplements.lawful : Lawful ECCSupplements := ⟨by
  rintro (⟨_, l⟩ | l) <;> exact congrArg (_ <$> ·) (ofSequence_sequenceOf l)⟩
instance ECPKSupplements.lawful : Lawful ECPKSupplements := ⟨fun _ => by unfold ECPKSupplements.syntax; simp⟩
instance ECPrivateKey.lawful : Lawful ECPrivateKey := ⟨fun _ => by unfold ECPrivateKey.syntax; simp⟩
instance ECIESParameters.lawful : Lawful ECIESParameters := ⟨fun _ => by unfold ECIESParameters.syntax; simp⟩
instance ECWKTParameters.lawful : Lawful ECWKTParameters := ⟨fun _ => by unfold ECWKTParameters.syntax; simp⟩
instance y.lawful : Lawful (Bool ⊕ Bytes) := ⟨by
  rintro (_ | f)
  · rfl
  · exact congrArg (Sum.inr <$> ·) (ofValue_value f)⟩

instance ECDSA_Sig_Value.lawful : Lawful ECDSA_Sig_Value := ⟨by
  have (i : Int) : (ofValue (value i) : Option (Bool ⊕ Bytes)) = none := rfl
  have (a : Bool ⊕ Bytes) : (ofValue (value a) : Option Int) = none := by cases a <;> rfl
  rintro ⟨_, _, _ | _, _ | _⟩ <;> (unfold ECDSA_Sig_Value.syntax; simp [*])⟩

instance ECDSA_Signature.lawful : Lawful ECDSA_Signature := ⟨by
  rintro (S | _)
  · exact congrArg (ECDSA_Signature.two_ints_plus <$> ·) (ofValue_value S)
  · unfold ECDSA_Signature.syntax; simp⟩

instance ECIES_Ciphertext_Value.lawful : Lawful ECIES_Ciphertext_Value :=
  ⟨fun _ => by unfold ECIES_Ciphertext_Value.syntax; simp⟩
instance ASN1SharedInfo.lawful : Lawful ASN1SharedInfo := ⟨fun _ => by unfold ASN1SharedInfo.syntax; simp⟩
instance SEC1_PDU.lawful : Lawful SEC1_PDU := ⟨by
  rintro (x | x | x | x | x) <;> exact congrArg (_ <$> ·) (ofValue_value x)⟩

/-- C.2: the identifiers of the hash functions are those of RFC 8017. -/
theorem hash_identifiers : sha_1 = Rfc8017.id_sha1 ∧ id_sha224 = Rfc8017.id_sha224 ∧ id_sha256 = Rfc8017.id_sha256 ∧
    id_sha384 = Rfc8017.id_sha384 ∧ id_sha512 = Rfc8017.id_sha512 := by decide

/-- C.2, C.3, C.5: within each information object set the identifiers are unique, and each has an encoding. -/
theorem identifiers_unique : ∀ s ∈ [HashFunctions, ECPKAlgorithms, ECCAlgorithmSet, KDFSet, SYMENCSet, MACSet, KeyWrapSet],
    (s.map (·.1)).Nodup ∧ ∀ a ∈ s, (oidContents a.1).isSome := by decide +kernel

end Standards.Sec1.ASN1
