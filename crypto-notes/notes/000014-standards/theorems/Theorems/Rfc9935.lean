import Standards.Rfc9935
import Theorems.Fips203
import Theorems.Pkix

/-! What RFC 9935 asserts. -/
namespace Standards.Rfc9935
open X690 Pkix KeyFormat Fips203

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

/-- 4 and 6: the sizes in the types are those of FIPS 203. -/
theorem sizes :
    (Vector Byte (size Algorithm.ml_kem_512) = ML_KEM_512_PublicKey ∧
      PrivateKey Algorithm.ml_kem_512 = ML_KEM_512_PrivateKey) ∧
    (Vector Byte (size Algorithm.ml_kem_768) = ML_KEM_768_PublicKey ∧
      PrivateKey Algorithm.ml_kem_768 = ML_KEM_768_PrivateKey) ∧
    (Vector Byte (size Algorithm.ml_kem_1024) = ML_KEM_1024_PublicKey ∧
      PrivateKey Algorithm.ml_kem_1024 = ML_KEM_1024_PrivateKey) := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem table1 : (KeyFormat.set (A := Algorithm)).map (fun a : Algorithm => let _ := a.parameters;
      [size a, 768 * k + 96, 32 * (du * k + dv)]) = [[800, 1632, 768], [1184, 2400, 1088], [1568, 3168, 1568]] := by
  decide

/-- 5: the rule says that the bits are among those of the object, and RFC 5280 asks for nothing more. -/
theorem keyUsage_iff (a : Algorithm) (cA : Bool) (u : KeyUsage) :
    keyUsage u ↔ u.hasOnly (pk a).keyUsage ∧ u.conforms cA := by
  revert u; rw [KeyUsage.forall]; cases a <;> decide +revert +kernel

variable [ParameterSet]

/-- 6: a generated pair is the seed with its public key. -/
theorem generate_eq (seed : 𝔹 64) : generate (some seed) = (fromSeed seed).map fun x => some (seed, x.1) := by
  simp [generate, Option.map_eq_bind]

/-- 6: 66 bytes, which begin with 0x8040. -/
theorem encode_seed (seed : 𝔹 64) : encode (.seed seed : ML_KEM_PrivateKey) = some (0x80 :: 0x40 :: seed) :=
  SeedOrExpanded.encode_seed (by decide) seed

theorem tags {K : ML_KEM_PrivateKey} {X : Bytes} (h : encode K = some X) :
    X.head? = some (match K with | .seed _ => 0x80 | .expandedKey _ => 0x04 | .both .. => 0x30) := by
  rw [SeedOrExpanded.head h]; cases K <;> rfl

private theorem parts {seed ek dk} (h : fromSeed seed = some (ek, dk)) :
    extract dk = ek ∧ (slice dk (768 * k + 32) (768 * k + 64) : 𝔹 32) = H ek := by
  simp only [fromSeed, ML_KEM.KeyGen_internal, bind, pure, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨ek, dk⟩, -, rfl, rfl⟩ := h
  constructor <;> ext1 i hi <;> simp [extract, Vector.getElem_append] <;> grind

/-- 6: both ways give the same public key. -/
theorem extract_fromSeed {seed ek dk} (h : fromSeed seed = some (ek, dk)) : extract dk = ek := (parts h).1

/-- 8: the hash check passes on what a seed gives. -/
theorem hashCheck_fromSeed {seed ek dk} (h : fromSeed seed = some (ek, dk)) : DecapsulationKeyCheck dk = some dk := by
  have first (h) : first (768 * k + 96) dk.toList h = dk := by simp [← Vector.toList_inj, List.take_of_length_le]
  obtain ⟨h₁, h₂⟩ := parts h
  simp [DecapsulationKeyCheck, first, h₂, ← h₁, extract]

/-- 8: a key in both forms passes if and only if the forms give the same expanded key. -/
theorem expand_both (seed dk dk') :
    expand (.both seed dk) = some (some dk') ↔ expand (.seed seed) = some (some dk') ∧ dk = dk' := by
  cases h : fromSeed seed with
  | none => simp [expand, h]
  | some x => have := hashCheck_fromSeed (ek := x.1) (dk := x.2) h; simp [expand, h]; grind

/-- 7: the keys are those of Algorithm 19. -/
theorem KeyGen19b_eq (d z) : (KeyGen19b d z).map (·.map fun x => (x.1, x.2.1)) = ML_KEM.KeyGen d z := by
  cases d <;> cases z <;> simp [KeyGen19b, ML_KEM.KeyGen, Option.map_bind]

/-- 7: the two values that are returned form a seed of the keys. -/
theorem fromSeed_KeyGen19b {d z ek dk d' z'} (h : KeyGen19b d z = some (some (ek, dk, d', z'))) :
    fromSeed (d' ++ z') = some (ek, dk) := by
  cases d <;> cases z <;> simp [KeyGen19b, Option.bind_eq_some_iff] at h
  obtain ⟨h, rfl, rfl⟩ := h
  have e (x y : 𝔹 32) : (slice (x ++ y) 0 32 : 𝔹 32) = x ∧ (slice (x ++ y) 32 64 : 𝔹 32) = y := by
    constructor <;> ext1 i hi <;> rw [getElem_slice]
    · simpa using Vector.getElem_append_left hi
    · simpa using Vector.getElem_append_right (xs := x) (ys := y) (i := 32 + i) (by omega) (by omega)
  rw [fromSeed, (e ..).1, (e ..).2, h]

end Standards.Rfc9935
