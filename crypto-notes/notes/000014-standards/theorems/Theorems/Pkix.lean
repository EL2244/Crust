import Standards.Pkix.Lemmas

/-! Each key has one encoding, and each encoding one key. -/
namespace Standards.Pkix
open X690 KeyFormat

theorem octets_iff (n : Nat) (x : Bits) (y : Vector Byte n) : octets n x = some y ↔ bitsOfBytesMsb y = x :=
  octets_eq_some

theorem decode_iff_encode (X : Bytes) :
    (∀ a : SubjectPublicKeyInfo, decode X = some a ↔ encode a = some X) ∧
    (∀ a : KeyUsage, decode X = some a ↔ encode a = some X) ∧
    (∀ a : SIGNED, decode X = some a ↔ encode a = some X) ∧
    (∀ a : Attribute, decode X = some a ↔ encode a = some X) ∧
    (∀ a : OneAsymmetricKey, decode X = some a ↔ encode a = some X) ∧
    (∀ s n (a : SeedOrExpanded s n), decode X = some a ↔ encode a = some X) :=
  ⟨fun _ => decode_eq_some, fun _ => decode_eq_some, fun _ => decode_eq_some, fun _ => decode_eq_some,
    fun _ => decode_eq_some, fun _ _ _ => decode_eq_some⟩

variable {A : Type} [KeyFormat A] [LawfulFormat A]

theorem decode_publicKey_iff (X : Bytes) (P : PublicKey A) :
    decode X >>= SubjectPublicKeyInfo.publicKey A = some P ↔ encode P.subjectPublicKeyInfo = some X := by
  simp [Option.bind_eq_some_iff, publicKey_eq_some, decode_eq_some]

theorem decode_keyPackage_iff (X : Bytes) (K : KeyPackage A) :
    decode X >>= OneAsymmetricKey.keyPackage A = some K ↔ K.oneAsymmetricKey >>= encode = some X := by
  simp [Option.bind_eq_some_iff, keyPackage_eq_some, decode_eq_some, and_comm]

/-- What was signed is the part of the input that follows the first identifier and length octets. -/
theorem toBeSigned_infix {X : Bytes} {S : SIGNED} (h : decode X = some S) :
    ∃ L M rest, S.toBeSigned.encode = some M ∧ X = 0x30 :: L ++ M ++ rest ∧
      lengthOctets (M ++ rest).length = some L := by
  obtain ⟨C, L, hC, hL, rfl⟩ := Value.encode_eq_some.1 (decode_eq_some.1 h)
  simp only [value, Value.contents, encodeAll_cons (v := S.toBeSigned), bind, pure, Option.bind_eq_some_iff,
    Option.some.injEq] at hC
  obtain ⟨M, hM, rest, -, rfl⟩ := hC
  exact ⟨L, M, rest, hM, by simp [value, Value.identifier], hL⟩

/-- The first octet tells the form of a private key. -/
theorem SeedOrExpanded.head {s n : Nat} {k : SeedOrExpanded s n} {X : Bytes} (h : encode k = some X) :
    X.head? = some (match k with | seed _ => 0x80 | expandedKey _ => 0x04 | both .. => 0x30) := by
  obtain ⟨C, L, -, -, rfl⟩ := Value.encode_eq_some.1 h
  cases k <;> rfl

theorem SeedOrExpanded.encode_seed {s n : Nat} (h : s ≤ 127) (x : Vector Byte s) :
    encode (seed x : SeedOrExpanded s n) = some (0x80 :: .ofNat 8 s :: x) := by
  simp [encode, value, Value.implicit, Value.contents, Value.encode, encoding, lengthOctets, h, Value.identifier]

end Standards.Pkix
