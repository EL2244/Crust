import Standards.Rfc9881
import Theorems.Fips204
import Theorems.Pkix

/-! What RFC 9881 asserts. -/
namespace Standards.Rfc9881
open X690 Pkix KeyFormat
open Fips204 hiding PublicKey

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

/-- 4 and 6: the sizes in the types are those of FIPS 204. -/
theorem sizes :
    (@Fips204.PublicKey ML_DSA_44 = ML_DSA_44_PublicKey ∧ @ML_DSA_PrivateKey ML_DSA_44 = ML_DSA_44_PrivateKey) ∧
    (@Fips204.PublicKey ML_DSA_65 = ML_DSA_65_PublicKey ∧ @ML_DSA_PrivateKey ML_DSA_65 = ML_DSA_65_PrivateKey) ∧
    (@Fips204.PublicKey ML_DSA_87 = ML_DSA_87_PublicKey ∧ @ML_DSA_PrivateKey ML_DSA_87 = ML_DSA_87_PrivateKey) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> congr 1

theorem table2 : (KeyFormat.set (A := Algorithm)).map (fun a : Algorithm => let _ := a.parameters;
      [k, ℓ, η, lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k, size a,
        32 + 32 + 64 + 32 * ((ℓ + k) * bitlen (2 * η) + d * k)]) =
    [[4, 4, 2, 2420, 1312, 2560], [6, 5, 4, 3309, 1952, 4032], [8, 7, 2, 4627, 2592, 4896]] := by decide +kernel

/-- 5: the rule says that the bits are among those of the object. -/
theorem keyUsage_iff (a : Algorithm) (cA : Bool) (u : KeyUsage) :
    keyUsage cA u ↔ u.hasOnly (pk a).keyUsage ∧ u.conforms cA := by
  revert u; rw [KeyUsage.forall]; cases a <;> decide +revert +kernel

section
variable [ParameterSet]

/-- 6: 34 bytes, which begin with 0x8020. -/
theorem encode_seed (ξ : 𝔹 32) : encode (.seed ξ : ML_DSA_PrivateKey) = some (0x80 :: 0x20 :: ξ) :=
  SeedOrExpanded.encode_seed (by decide) ξ

theorem tags {K : ML_DSA_PrivateKey} {X : Bytes} (h : encode K = some X) :
    X.head? = some (match K with | .seed _ => 0x80 | .expandedKey _ => 0x04 | .both .. => 0x30) := by
  rw [SeedOrExpanded.head h]; cases K <;> rfl

/-- 8.1: the keys are those of Algorithm 1, and the seed gives them again. -/
theorem KeyGen_eq (ξ) : (KeyGen ξ).map (·.map (·.2)) = ML_DSA.KeyGen ξ := by
  cases ξ <;> simp [KeyGen, ML_DSA.KeyGen, Option.map_bind]

theorem expand_KeyGen {r ξ pk sk} (h : KeyGen r = some (some (ξ, pk, sk))) : expand (.seed ξ) = some (some sk) := by
  cases r <;> simp [KeyGen, Option.bind_eq_some_iff] at h
  simp [expand, ← h.2, h.1]

/-- 8.2: a key in both forms passes if and only if the forms give the same expanded key. -/
theorem expand_both (ξ sk sk') :
    expand (.both ξ sk) = some (some sk') ↔ expand (.seed ξ) = some (some sk') ∧ sk = sk' := by
  simp [expand, Option.bind_eq_some_iff]; grind

/-- C.4: a key that was generated passes, and gives its public key. -/
theorem regenerate_KeyGen {ξ pk sk} (h : ML_DSA.KeyGen_internal ξ = some (pk, sk)) : regenerate sk = some (some pk) := by
  simp only [ML_DSA.KeyGen_internal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨Â, hA, s, -, rfl, rfl⟩ := h
  simp [-List.append_assoc, regenerate, skDecode_skEncode, hA]

theorem Signμ_internal_false (sk M' rnd) : Signμ_internal sk false M' rnd = ML_DSA.Sign_internal sk M' rnd := rfl

/-- Figure 1: a context of 256 bytes is taken for the beginning of the message. -/
theorem Computeμ_long (pk M) {ctx : Bytes} (h : ctx.length = 256) :
    Computeμ pk M ctx = Computeμ pk (BytesToBits ctx ++ M) := by
  have : IntegerToBytes 256 1 = IntegerToBytes 0 1 := by decide +kernel
  simp [Computeμ, h, this, BytesToBits_eq, bitsOfBytesLsb]

/-- D: the two steps give the signature of `ML-DSA.Sign`. -/
theorem Signμ_Computeμ {ξ pk sk} (h : ML_DSA.KeyGen_internal ξ = some (pk, sk)) (M : Bits) {ctx : Bytes}
    (hctx : ctx.length ≤ 255) (rnd : RBG 32) : Signμ sk (Computeμ pk M ctx) rnd = ML_DSA.Sign sk M ctx rnd := by
  obtain ⟨_, _, _, _, _, _, _, -, -, hsk, -⟩ := KeyGen_internal_spec h
  have first (μ : 𝔹 64) (h) : first 64 μ.toList h = μ := by simp [← Vector.toList_inj, List.take_of_length_le]
  cases rnd <;> simp [Signμ, ML_DSA.Sign, Nat.not_lt.2 hctx, first, Signμ_internal, ML_DSA.Sign_internal, hsk, Computeμ,
    BytesToBits_eq, bitsOfBytesLsb]

/-- D: the original routine verifies. -/
theorem Verify_Signμ {ξ pk sk M ctx rnd σ} (h : ML_DSA.KeyGen_internal ξ = some (pk, sk)) (hctx : ctx.length ≤ 255)
    (hs : Signμ sk (Computeμ pk M ctx) rnd = some (some σ)) : ML_DSA.Verify pk M σ ctx = some true :=
  Verify_Sign (ξ := some ξ) (by simp [ML_DSA.KeyGen, h]) (Signμ_Computeμ h M hctx rnd ▸ hs)

end

/-- 3: a signature is accepted under the public key, in whichever form the private key is given. -/
theorem verify_sign {K : KeyPackage Algorithm} {ξ pk sk toBeSigned rnd S}
    (h : ML_DSA.KeyGen_internal (P := K.algorithm.parameters) ξ = some (pk, sk))
    (hK : @expand K.algorithm.parameters K.privateKey = some (some sk))
    (hs : sign K toBeSigned rnd = some (some S)) : verify ⟨K.algorithm, pk⟩ S = some true := by
  let _ := K.algorithm.parameters
  cases hM : toBeSigned.encode <;> simp [sign, hM, hK, Option.bind_eq_some_iff] at hs
  obtain ⟨_ | σ, hσ, hs⟩ := hs <;> simp at hs
  have t : takes SignatureAlgorithms K.identifier (absent (KeyFormat.pk K.algorithm).id) := by
    unfold KeyPackage.identifier; cases K.algorithm <;> decide
  simpa [← hs, verify, PublicKey.subjectPublicKeyInfo, t, hM] using
    Verify_Sign (ξ := some ξ) (by simp [ML_DSA.KeyGen, h]) hσ

/-- 3: what is accepted. -/
theorem of_verify {P S} (h : verify P S = some true) : let _ := P.algorithm.parameters
    ∃ M σ, S.toBeSigned.encode = some M ∧ S.signature = bitsOfBytesMsb σ.toList ∧
      ML_DSA.Verify P.key (BytesToBits M) σ [] = some true := by
  simp only [verify] at h
  repeat' split at h
  all_goals first | cases h | skip
  exact ⟨_, _, ‹_›, (octets_eq_some.1 ‹_›).symm, h⟩

/-- 6: a package is consistent if its parts come from one seed. -/
theorem consistent_KeyGen {K : KeyPackage Algorithm} {ξ pk sk}
    (h : @ML_DSA.KeyGen_internal K.algorithm.parameters _ ξ = some (pk, sk))
    (hK : @expand K.algorithm.parameters K.privateKey = some (some sk)) :
    consistent K = some (K.publicKey.all (· = pk)) := by
  simp [consistent, hK, @regenerate_KeyGen K.algorithm.parameters _ _ _ h]

/-- 3: a signature is accepted only under the identifier of the key. -/
theorem verify_takes {P S} (h : verify P S = some true) : S.algorithmIdentifier = P.subjectPublicKeyInfo.algorithm := by
  by_cases t : takes SignatureAlgorithms S.algorithmIdentifier P.subjectPublicKeyInfo.algorithm
  · simp [takes, SignatureAlgorithms, sa_ml_dsa_44, sa_ml_dsa_65, sa_ml_dsa_87, pk_ml_dsa_44, pk_ml_dsa_65,
      pk_ml_dsa_87] at t; grind
  · simp [verify, t] at h

end Standards.Rfc9881
