import Standards.Rfc8410
import Theorems.Pkix
import Theorems.Rfc8032

/-! What RFC 8410 asserts, and how RFC 9295 changes it. -/
namespace Standards.Rfc8410
open X690 Pkix KeyFormat

instance : LawfulFormat Algorithm where
  mem_set a := by cases a <;> simp [KeyFormat.set]
  id_inj a b := by cases a <;> cases b <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)
  read_eq_some _ _ _ := decode_eq_some

theorem publicKey_eq_some (X : Bytes) (P : PublicKey Algorithm) :
    decode X >>= SubjectPublicKeyInfo.publicKey Algorithm = some P ↔ encode P.subjectPublicKeyInfo = some X :=
  decode_publicKey_iff X P

theorem keyPackage_eq_some (X : Bytes) (K : KeyPackage Algorithm) :
    decode X >>= OneAsymmetricKey.keyPackage Algorithm = some K ↔ K.oneAsymmetricKey >>= encode = some X :=
  decode_keyPackage_iff X K

/-- 5: RFC 9295 only restricts, except that it lets an end entity certificate serve for revocation lists alone. -/
theorem keyUsage_of_Rfc9295 (a : Algorithm) (cA cRLIssuer : Bool) (u : KeyUsage)
    (h : Rfc9295.keyUsage a cA cRLIssuer u) : keyUsage a cA u ∨ ¬cA ∧ u.has cRLSign ∧ u.hasOnly [cRLSign] := by
  revert u; rw [KeyUsage.forall]; cases a <;> decide +revert +kernel

theorem keyUsage_differs : let only (b : Fin 9) : KeyUsage := ⟨.ofFn (· = b)⟩
    (Rfc9295.keyUsage .Ed25519 false false (only cRLSign) ∧ ¬keyUsage .Ed25519 false (only cRLSign)) ∧
    (keyUsage .Ed25519 true (only digitalSignature) ∧ ¬Rfc9295.keyUsage .Ed25519 true false (only digitalSignature)) := by
  decide +kernel

/-- 9: the bits that RFC 9295 allows are those of the objects, and encipherOnly or decipherOnly. -/
theorem Rfc9295.keyUsage_hasOnly (a : Algorithm) (cA cRLIssuer : Bool) (u : KeyUsage)
    (h : keyUsage a cA cRLIssuer u) :
    u.hasOnly ((pk a).keyUsage ++ if u.has keyAgreement then [encipherOnly, decipherOnly] else []) := by
  revert u; rw [KeyUsage.forall]; cases a <;> decide +revert +kernel

/-- 6: a signature is accepted under the public key. -/
theorem verify_sign {K toBeSigned S} (e) (h : sign K toBeSigned = some S) :
    verify e ⟨K.algorithm, publicKey _ K.privateKey⟩ S := by
  obtain ⟨a, k, _, _⟩ := K
  have t (id) (h : id = id_Ed25519 ∨ id = id_Ed448) :
      ¬takes [sa_Ed25519, sa_Ed448] (absent id) (absent id) = false := by
    rcases h with rfl | rfl <;> decide
  cases hM : toBeSigned.encode <;> cases a <;> simp [-Nat.reducePow, sign, hM] at h
  · obtain ⟨short, rfl⟩ := h
    simp [-Nat.reducePow, verify, hM, short, publicKey, Rfc8032.Ed25519.verify_sign]
    exact if_no (t _ (.inl rfl)) ..
  · subst h
    simp [verify, hM, publicKey, Rfc8032.Ed448.verify_sign]
    exact if_no (t _ (.inr rfl)) ..

/-- 6: what is accepted under a key for Ed25519. -/
theorem verify_Ed25519 {e A S} (h : verify e ⟨.Ed25519, A⟩ S) : ∃ M σ short, S.toBeSigned.encode = some M ∧
    S.signature = bitsOfBytesMsb σ.toList ∧ Rfc8032.Ed25519.verify e .Ed25519 A M σ short := by
  simp only [verify] at h
  repeat' split at h
  all_goals first | cases h | skip
  exact ⟨_, _, ‹_›, ‹_›, (octets_eq_some.1 ‹_›).symm, h⟩

/-- 6: what is accepted under a key for Ed448. -/
theorem verify_Ed448 {e A S} (h : verify e ⟨.Ed448, A⟩ S) : ∃ M σ, S.toBeSigned.encode = some M ∧
    S.signature = bitsOfBytesMsb σ.toList ∧ Rfc8032.Ed448.verify e (.Ed448 noContext) A M σ := by
  simp only [verify] at h
  repeat' split at h
  all_goals first | cases h | skip
  exact ⟨_, _, ‹_›, (octets_eq_some.1 ‹_›).symm, Id.run_pure (α := Bool) _ ▸ h⟩

/-- 6: a signature is accepted only under the identifier of the key, and only for EdDSA. -/
theorem verify_takes {e P S} (h : verify e P S) :
    S.algorithmIdentifier = P.subjectPublicKeyInfo.algorithm ∧ (P.algorithm = .Ed25519 ∨ P.algorithm = .Ed448) := by
  by_cases t : takes [sa_Ed25519, sa_Ed448] S.algorithmIdentifier P.subjectPublicKeyInfo.algorithm
  · refine ⟨by simp [takes, sa_Ed25519, sa_Ed448, pk_Ed25519, pk_Ed448] at t; grind, ?_⟩
    obtain ⟨_ | _ | _ | _, A⟩ := P <;> simp [verify, t] at h ⊢ <;> split at h <;> simp at h
  · simp [verify, t] at h

/-- A: a public key that is rejected for its format verifies nothing. -/
theorem wellFormed_of_verify {e P S} (h : verify e P S) : wellFormed P := by
  obtain ⟨_ | _ | _ | _, A⟩ := P
  · rfl
  · rfl
  · obtain ⟨M, σ, short, -, -, h⟩ := verify_Ed25519 h
    cases d : Rfc8032.Ed25519.decode A <;> simp [wellFormed, Rfc8032.Ed25519.verify, d] at h ⊢
    repeat' split at h
    all_goals cases h
  · obtain ⟨M, σ, -, -, h⟩ := verify_Ed448 h
    cases d : Rfc8032.Ed448.decode A <;> simp [wellFormed, Rfc8032.Ed448.verify, d] at h ⊢
    repeat' split at h
    all_goals cases h

end Standards.Rfc8410
