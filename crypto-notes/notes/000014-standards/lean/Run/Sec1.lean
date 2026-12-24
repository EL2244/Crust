import Run.Sp800186
import Standards.Fips202.Fast
import Standards.Sec1.Requirements

/-! Hash functions, MAC, encryption and key wrap schemes are given by their place in the lists below. -/
namespace Run.Sec1
open Standards Standards.Sec1 Run.Domain
open Run.Sp800186 (onDomain isPrime decoded bit)

/-- A function small enough for the limit on lengths to be reached. -/
def small : Hash := ⟨2, 1, 12, fun M _ => #v[.ofNat 8 (natOfBytesBE (1 :: M) % 251)], by decide⟩
def sha3 (L : Nat) (H : Bits → Vector Bool (8 * L)) (h : 0 < L ∧ L ≤ 64 := by decide) : Hash :=
  .ofBitsLsb 200 L (2 ^ 61) (fun M _ => H M) (by omega)

def hashes : List Hash := [SHA1, SHA224, SHA256, SHA384, SHA512, Fips180.SHA512_224.bytes, Fips180.SHA512_256.bytes,
  sha3 28 Fips202.SHA3_224, sha3 32 Fips202.SHA3_256, sha3 48 Fips202.SHA3_384, sha3 64 Fips202.SHA3_512,
  sha3 32 (Fips202.SHAKE128 · _), sha3 64 (Fips202.SHAKE256 · _), small]
def macs : List MAC := [HMAC_SHA_1_160, HMAC_SHA_1_80, HMAC_SHA_224_112, HMAC_SHA_224_224, HMAC_SHA_256_128,
  HMAC_SHA_256_256, HMAC_SHA_384_192, HMAC_SHA_384_384, HMAC_SHA_512_256, HMAC_SHA_512_512,
  CMAC_AES 4, CMAC_AES 6, CMAC_AES 8, HMAC 8 1 (fun M _ => bitsMsb (.ofNat _ (natOfBitsMsb (1 :: M) % 251))) 8,
  ⟨1, 1, fun _ _ => none⟩]
def encs : List ENC := [XOR, AES_CBC 4, AES_CBC 6, AES_CBC 8, AES_CTR 4, AES_CTR 6, AES_CTR 8]
def wraps : List WRAP := [AES_KW 4, AES_KW 6, AES_KW 8]

def pick {α : Type} (l : List α) : Reader α := do l[← nat]?
def octets (n : Nat) : Reader (Vector Byte n) := do vector? n (← bytes)
def int : Reader Int := do
  let .int i ← value | failure
  pure i
def interval (n : Nat) : Reader (Interval n) := do
  let d ← nat
  if h : _ then pure ⟨d, h⟩ else failure
def level : Reader Level := do
  let t ← nat
  if h : _ then pure ⟨t, h⟩ else failure
/-- The remaining arguments as the draws of a loop, of which the last is repeated. -/
def draws {α : Type} (x : Reader α) : Reader (Nat → α) := do
  let l ← (← get).mapM fun _ => x
  let last ← l.getLast?
  pure fun i => l.getD i last
/-- The test of primality for 0, and otherwise a test that refuses the argument only. -/
def primality : Reader (Nat → Bool) := do
  let x ← nat
  pure (if x = 0 then isPrime else (· ≠ x))
def out (x : Option Bytes) : List Value := [x.elim .fail .bytes]
def outElem {K : Fq} (x : Option K) : List Value := [x.elim .fail showElem]

def ecies {K : Fq} (T : Domain K) : Reader (ECIES K) := do
  pure { T, KDF := ANSI_X9_63_KDF (← pick hashes), MAC := ← pick macs, ENC := ← pick encs,
         cofactor := ← flag, compress := ← flag, backwards := ← flag }

instance (S H) {K} (E : Curve K) : Decidable (CurveFromSeed S H E) :=
  match K, E with | Fq.prime _, _ | Fq.binary .., _ => by unfold CurveFromSeed; infer_instance
instance (S H) {K} (T : Domain K) : Decidable (PointFromSeed S H T) := by unfold PointFromSeed; infer_instance
instance (S H) {K} (T : Domain K) : Decidable (RecommendedSelection S H T) := by
  unfold RecommendedSelection; infer_instance
instance (K) : Decidable (RecommendedField K) := by unfold RecommendedField; split <;> infer_instance
instance {m r odd} (E : Curve (.binary m r odd)) : Decidable (Koblitz E) := by unfold Koblitz; infer_instance
instance {K} (T : Domain K) (U) : Decidable (PermittedKeyPair T U) := by unfold PermittedKeyPair; infer_instance
instance (test t) {K} (T : Domain K) : Decidable (PermittedDomain test t T) :=
  match K, T with | Fq.prime _, _ | Fq.binary .., _ => by unfold PermittedDomain; infer_instance
instance {K} (T : Domain K) (Q) : Decidable (PermittedPublicKey T Q) := by unfold PermittedPublicKey; infer_instance
instance {K} (T : Domain K) (H f I Q M) : Decidable (SelfSigned T H f I Q M) := by unfold SelfSigned; infer_instance
instance {K} (T : Domain K) (c Q) : Decidable (RecommendedPublicKey T c Q) := by
  unfold RecommendedPublicKey; infer_instance
instance {K} (T : Domain K) (Q₁ Q₂) : Decidable (RecommendedPublicKeys T Q₁ Q₂) := by
  unfold RecommendedPublicKeys; infer_instance
instance (H t c) : Decidable (PermittedHash H t c) := by unfold PermittedHash; infer_instance
instance (H t) : Decidable (RecommendedHash H t) := by unfold RecommendedHash; infer_instance
instance (y t) : Decidable (PermittedLevel y t) := by unfold PermittedLevel; infer_instance
instance (y t) : Decidable (RecommendedLevel y t) := by unfold RecommendedLevel; infer_instance
instance (l) : Decidable (SuffixFree l) := by unfold SuffixFree; infer_instance
instance (I) : Decidable (RecommendedSharedInfo I) := by unfold RecommendedSharedInfo; infer_instance
instance {K} (S : ECIES K) : Decidable S.RecommendedMode := by unfold ECIES.RecommendedMode; infer_instance

section
open ASN1 X690

instance (S) (D : ECDomainParameters) : Decidable (D.PermittedName S) := by
  unfold ECDomainParameters.PermittedName; split <;> infer_instance
instance (D : SpecifiedECDomain) (H) : Decidable (D.PermittedVersion H) := by
  unfold SpecifiedECDomain.PermittedVersion; infer_instance
instance (R : ECPKRestrictions) : Decidable R.PermittedAlgorithms := by
  unfold ECPKRestrictions.PermittedAlgorithms; infer_instance
instance (D : SpecifiedECDomain) : Decidable (D.RecommendedCofactor) := by
  unfold SpecifiedECDomain.RecommendedCofactor; infer_instance
instance (S a) : Decidable (PermittedIdentifier S a) := by unfold PermittedIdentifier; infer_instance
instance (a P) : Decidable (RecommendedParameters a P) := by unfold RecommendedParameters; split <;> infer_instance
instance (k : ECPrivateKey) (n) : Decidable (k.PermittedLength n) := by unfold ECPrivateKey.PermittedLength; infer_instance
instance (a) : Decidable (PermittedPrivateKeyAlgorithm a) := by unfold PermittedPrivateKeyAlgorithm; infer_instance
instance (x : SpecifiedECDomain) : Decidable x.PermittedIdentifiers := by
  unfold SpecifiedECDomain.PermittedIdentifiers; infer_instance
instance (x : SubjectPublicKeyInfo) : Decidable x.PermittedIdentifiers := by
  unfold SubjectPublicKeyInfo.PermittedIdentifiers; infer_instance
instance (x : ECPKRestrictions) : Decidable x.PermittedIdentifiers := by
  unfold ECPKRestrictions.PermittedIdentifiers; infer_instance
instance (x : ECIESParameters) : Decidable x.PermittedIdentifiers := by
  unfold ECIESParameters.PermittedIdentifiers; infer_instance
instance (x : ECWKTParameters) : Decidable x.PermittedIdentifiers := by
  unfold ECWKTParameters.PermittedIdentifiers; infer_instance
instance (R : ECPKRestrictions) (a) : Decidable (R.PermittedUse a) := by unfold ECPKRestrictions.PermittedUse; infer_instance
instance {K} (E : Standards.Curve K) (Q) (S : ECCSupplements) : Decidable (S.PermittedMultiples E Q) := by
  unfold ECCSupplements.PermittedMultiples; split <;> infer_instance
instance (k : ECPrivateKey) (b) : Decidable (k.PermittedParameters b) := by
  unfold ECPrivateKey.PermittedParameters; split <;> infer_instance
instance {K} (k : ECPrivateKey) (T : Domain K) : Decidable (k.PermittedPublicKey T) := by
  unfold ECPrivateKey.PermittedPublicKey; infer_instance
instance (a) : Decidable (PermittedWithSHA1 a) := by unfold PermittedWithSHA1; infer_instance

/-- Decodes a value of the type and encodes it again. -/
def again (name : String) (α : Type) [Syntax α] : Op :=
  op s!"asn1-{name}" do pure (out ((decode (← bytes) : Option α).bind encode))

def showOID (id : OID) : Value := .bytes ((X690.Value.oid id).encode.getD [])
def showField : Fq → List Value
  | Fq.prime p => [.int p]
  | Fq.binary m r _ => [.bits [], .int m, .int r.toNat]
def parms : Parms → Int
  | .absent => 0 | .NULL => 1 | .HashAlgorithm => 2 | .KeyDerivationFunction => 3 | .ECDomainParameters => 4
  | .ECPKRestrictions => 5 | .ECPKSupplements => 6 | .ECIESParameters => 7 | .ECWKTParameters => 8

def asn1 : List Op := [
  again "FieldID" FieldID, again "Curve" ASN1.Curve, again "ECDomainParameters" ECDomainParameters,
  again "SubjectPublicKeyInfo" SubjectPublicKeyInfo, again "ECPKRestrictions" ECPKRestrictions,
  again "ECPKSupplements" ECPKSupplements, again "ECPrivateKey" ECPrivateKey, again "ECIESParameters" ECIESParameters,
  again "ECWKTParameters" ECWKTParameters, again "ECDSA-Signature" ECDSA_Signature, again "SEC1-PDU" SEC1_PDU,
  op "asn1-field" do pure (((decode (← bytes) : Option FieldID).bind (·.field)).elim [.fail] showField),
  op "asn1-domain" do
    let some ⟨K, T⟩ := (decode (← bytes) : Option SpecifiedECDomain).bind (·.domain) | pure [.fail]
    pure (showField K ++ [showElem T.a, showElem T.b] ++ showPoint (some T.G) ++ [.int T.n, .int T.h]),
  -- The set consists of the identifiers after the first argument.
  op "asn1-name" do
    let D : ECDomainParameters ← decode (← bytes)
    let S ← (← get).mapM fun _ => do
      let some (ECDomainParameters.named id) := decode (← bytes) | failure
      pure id
    pure [truth (D.PermittedName S)],
  op "asn1-version" do let D : SpecifiedECDomain ← decode (← bytes); pure [truth (D.PermittedVersion (← pick hashes))],
  op "asn1-algorithms" do let R : ECPKRestrictions ← decode (← bytes); pure [truth R.PermittedAlgorithms],
  op "asn1-cofactor" do let D : SpecifiedECDomain ← decode (← bytes); pure [truth D.RecommendedCofactor],
  op "asn1-identifier" do
    let (S, a) := (← pick [HashFunctions, ECPKAlgorithms, ECCAlgorithmSet], ← decode (← bytes))
    pure [truth (PermittedIdentifier S a), (S.lookup a.algorithm).elim .fail (truth <| RecommendedParameters a ·),
      truth (PermittedPrivateKeyAlgorithm a)],
  op "asn1-key-length" do let k : ECPrivateKey ← decode (← bytes); pure [truth (k.PermittedLength (← nat))],
  op "asn1-sets-SpecifiedECDomain" do let x : SpecifiedECDomain ← decode (← bytes); pure [truth x.PermittedIdentifiers],
  op "asn1-sets-SubjectPublicKeyInfo" do let x : SubjectPublicKeyInfo ← decode (← bytes); pure [truth x.PermittedIdentifiers],
  op "asn1-sets-ECPKRestrictions" do let x : ECPKRestrictions ← decode (← bytes); pure [truth x.PermittedIdentifiers],
  op "asn1-sets-ECIESParameters" do let x : ECIESParameters ← decode (← bytes); pure [truth x.PermittedIdentifiers],
  op "asn1-sets-ECWKTParameters" do let x : ECWKTParameters ← decode (← bytes); pure [truth x.PermittedIdentifiers],
  op "asn1-use" do let R : ECPKRestrictions ← decode (← bytes); pure [truth (R.PermittedUse (← decode (← bytes)))],
  op "asn1-key-parameters" do let k : ECPrivateKey ← decode (← bytes); pure [truth (k.PermittedParameters (← flag))],
  op "asn1-sha1" do pure [truth (PermittedWithSHA1 (← decode (← bytes)))],
  -- The orders n. An identifier, the parameters that it names and those of the authority follow the value.
  op "asn1-denoted" do
    let (D, id, T, CA) : ECDomainParameters × Bytes × _ := (← decode (← bytes), ← bytes, ← domain, ← domain)
    pure [(D.domain (fun x => if (X690.Value.oid x).encode = id then T else none) CA).elim .fail (.int ·.2.n)],
  op "asn1-signature-bits" do
    pure [((decode (← bytes) : Option ECDSA_Signature).bind (·.bitString)).elim .fail .bits],
  op "oids" (pure ([prime_field, id_fieldType, ansi_X9_62, characteristic_two_field, gnBasis, tpBasis, ppBasis,
    id_characteristic_two_basis, sha_1, id_sha, id_sha224, id_sha256, id_sha384, id_sha512, id_ecPublicKey,
    id_publicKeyType, id_ecPublicKeyTypeRestricted, secg_scheme, id_ecPublicKeyTypeSupplemented,
    ecdsa_with_SHA1, ecdsa_with_Recommended, ecdsa_with_Specified, ecdsa_with_Sha224, ecdsa_with_Sha256,
    ecdsa_with_Sha384, ecdsa_with_Sha512, id_ecSigType, x9_63_scheme, dhSinglePass_stdDH_sha1kdf,
    dhSinglePass_cofactorDH_sha1kdf, mqvSinglePass_sha1kdf, mqvFull_sha1kdf, dhSinglePass_cofactorDH_recommendedKDF,
    dhSinglePass_cofactorDH_specifiedKDF, ecdh, dhSinglePass_stdDH_sha256kdf_scheme, dhSinglePass_stdDH_sha384kdf_scheme,
    dhSinglePass_stdDH_sha224kdf_scheme, dhSinglePass_stdDH_sha512kdf_scheme, dhSinglePass_cofactorDH_sha256kdf_scheme,
    dhSinglePass_cofactorDH_sha384kdf_scheme, dhSinglePass_cofactorDH_sha224kdf_scheme, dhSinglePass_cofactorDH_sha512kdf_scheme,
    mqvSinglePass_recommendedKDF, mqvSinglePass_specifiedKDF, mqvFull_recommendedKDF, mqvFull_specifiedKDF,
    ecmqv, mqvSinglePass_sha256kdf_scheme, mqvSinglePass_sha384kdf_scheme, mqvSinglePass_sha224kdf_scheme,
    mqvSinglePass_sha512kdf_scheme, mqvFull_sha256kdf_scheme, mqvFull_sha384kdf_scheme, mqvFull_sha224kdf_scheme,
    mqvFull_sha512kdf_scheme, x9_63_kdf, nist_concatenation_kdf, tls_kdf, ikev2_kdf, ecies_recommendedParameters,
    ecies_specifiedParameters, xor_in_ecies, tdes_cbc_in_ecies, aes128_cbc_in_ecies, aes192_cbc_in_ecies,
    aes256_cbc_in_ecies, aes128_ctr_in_ecies, aes192_ctr_in_ecies, aes256_ctr_in_ecies, hmac_full_ecies,
    hmac_half_ecies, cmac_aes128_ecies, cmac_aes192_ecies, cmac_aes256_ecies, ecwkt_recommendedParameters,
    ecwkt_specifiedParameters, aes128_key_wrap, aes192_key_wrap, aes256_key_wrap].map showOID)),
  op "sets" (pure ([HashFunctions, ECPKAlgorithms, ECDSAAlgorithmSet, ECDHAlgorithmSet, ECMQVAlgorithmSet, KDFSet,
    ECIESAlgorithmSet, SYMENCSet, MACSet, ECWKTAlgorithmSet, KeyWrapSet, ECCAlgorithmSet].flatMap fun l =>
      l.flatMap fun (id, P) => [showOID id, .int (parms P)]))] ++
  onDomain "asn1-point" (fun T => do pure (decoded (subjectPublicKey.point T.toCurve (← bits)))) ++
  onDomain "asn1-multiples" (fun {K} T => do
    let (Q, S) : Point K × ECCSupplements := (← point K, ← decode (← bytes))
    pure [truth (S.PermittedMultiples T.toCurve Q)]) ++
  onDomain "asn1-key-pair" (fun T => do let k : ECPrivateKey ← decode (← bytes); pure [truth (k.PermittedPublicKey T)]) ++
  onDomain "asn1-pair" (fun T => do
    let S : ECDSA_Signature ← decode (← bytes)
    pure ((S.pair T).elim [.fail] fun (r, s) => [.int r, .int s])) ++
  -- The parameters and the key pair as OpenSSL writes them, given the field identifier and the seed.
  onDomain "asn1-key" (fun T => do
    let (d, id, seed) := (← interval T.n, ← bytes, ← bits)
    let D : SpecifiedECDomain := ⟨1, ← decode id, ⟨FieldElement T.a, FieldElement T.b, if seed = [] then none else seed⟩,
      ECPoint false (some T.G), T.n, some T.h, none, .inl rfl⟩
    pure (out (encode (⟨privateKey T d, some (.specified D),
      subjectPublicKey (ECPoint false (generateKeyPair T d).Q)⟩ : ECPrivateKey)))) ++
  -- A signature with the optional components is refused.
  onDomain "verify-der" (fun {K} T => do
    let (H, Q, M, S) := (← pick hashes, ← point K, ← bytes, ← bytes)
    let some (ECDSA_Signature.two_ints_plus ⟨r, s, none, none⟩) := decode S | pure [truth false]
    pure [truth (verify T H Q M r s)]) ++
  -- The key must name the curve with the identifier that is the last argument.
  onDomain "dh-der" (fun T => do
    let (d, I, id) := (← interval T.n, ← bytes, ← bytes)
    pure (out do
      let I : SubjectPublicKeyInfo ← decode I
      guard (I.algorithm.algorithm = id_ecPublicKey ∧ I.algorithm.parameters = X690.Value.decode id)
      guard (I.subjectPublicKey.length % 8 = 0)
      let Q ← octetsToPoint T.toCurve (bitsToOctets (whole I.subjectPublicKey))
      guard (validatePublicKey T Q.val)
      elementToOctets (← DH T d Q)))
end

def ops : List Op := asn1 ++
  onDomain "encode" (fun {K} _ => do let P ← point K; pure [.bytes (pointToOctets true P), .bytes (pointToOctets false P)]) ++
  onDomain "decode" (fun T => do pure (decoded (octetsToPoint T.toCurve (← bytes)))) ++
  onDomain "keypair" (fun T => do let k := generateKeyPair T (← interval _); pure (.int k.d :: showPoint k.Q)) ++
  onDomain "validate" (fun T => do
    let Q ← pair; pure [truth (partiallyValidatePublicKey T Q), truth (validatePublicKey T Q)]) ++
  onDomain "dh" (fun {K} T => do let (d, Q) := (← interval _, ← point K); pure (outElem (DH T d Q) ++ outElem (cofactorDH T d Q))) ++
  onDomain "cdh" (fun {K} T => do pure (out ((cofactorDH T (← interval _) (← point K)).map (elementToOctets ·)))) ++
  -- The public key is decoded and validated first.
  onDomain "dh-encoded" (fun T => do
    let (d, Q) := (← interval T.n, ← bytes)
    pure (out do
      let Q ← octetsToPoint T.toCurve Q
      guard (validatePublicKey T Q.val)
      elementToOctets (← DH T d Q))) ++
  onDomain "mqv" (fun {K} T => do
    let (U₁, U₂) := (generateKeyPair T (← interval _), generateKeyPair T (← interval _))
    pure (out ((MQV T U₁ U₂ (← point K) (← point K)).map (elementToOctets ·)))) ++
  onDomain "bar" (fun {K} T => do pure [.int (bar T (← elem K, ← elem K))]) ++
  onDomain "integer" (fun T => do pure [.int (deriveInteger T (whole (← bytes)))]) ++
  -- The criterion is that r is at least the argument after the message.
  onDomain "sign" (fun T => do
    let (H, d, M, least) := (← pick hashes, ← interval _, ← bytes, ← nat)
    pure (showPair (← sign T H d M (← draws (interval _)) (least ≤ ·)))) ++
  onDomain "verify" (fun {K} T => do pure [truth (verify T (← pick hashes) (← point K) (← bytes) (← int) (← int))]) ++
  -- A key that is not valid is refused first.
  onDomain "verify-key" (fun {K} T => do
    let (H, Q, M, r, s) := (← pick hashes, ← pair, ← bytes, ← int, ← int)
    let Q' := Q.map fun (x, y) => (Sp800186.integerToFieldElement K x, Sp800186.integerToFieldElement K y)
    pure [truth (partiallyValidatePublicKey T Q && verify T H Q' M r s)]) ++
  onDomain "verify-own" (fun T => do
    pure [truth (verifyAlternative T (← pick hashes) (← interval _) (← bytes) (← int) (← int))]) ++
  -- The point of step 5 is given, whatever u₁ and u₂ are.
  onDomain "verify-with" (fun {K} T => do
    let (H, M, r, s, R) := (← pick hashes, ← bytes, ← int, ← int, ← point K)
    pure [truth (verifyWith T H M r s fun _ _ => R)]) ++
  onDomain "recover" (fun {K} T => do
    let (H, M, r, s, Q) := (← pick hashes, ← bytes, ← interval _, ← interval _, ← point K)
    pure (decoded (recover T H M r s (· = Q)) ++ decoded (recover T H M r s fun _ => true))) ++
  -- From the hash value: the key, and whether it is the first candidate.
  onDomain "recover-digest" (fun {K} T => do
    let (X, r, s, Q) := (← bytes, ← interval _, ← interval _, ← point K)
    let X' ← vector? X.length X
    let H : Hash ← if h : _ then pure ⟨128, X.length, 1000, fun _ _ => X', h⟩ else failure
    pure (decoded (recover T H [] r s (· = Q)) ++ [truth (recover T H [] r s (fun _ => true) = some Q)])) ++
  -- The message is I followed by the last octets of r and s.
  onDomain "self-sign" (fun T => do
    let (H, I, s) := (← pick hashes, ← bytes, ← interval _)
    let some (k, M) ← selfSign T H I (fun I (r, s) => I ++ [.ofNat 8 r, .ofNat 8 s]) (← draws (interval _)) s
      | pure [.fail]
    pure (.bytes M :: .int k.d :: showPoint k.Q)) ++
  onDomain "ecies-encrypt" (fun {K} T => do
    let S ← ecies T
    pure (out ((S.encrypt (← point K) (← bytes) (← bytes) (← bytes) (← interval _)).map ECIES.concatenate))) ++
  onDomain "ecies-decrypt" (fun T => do
    let S ← ecies T
    let (d, C, I₁, I₂) := (← interval _, ← bytes, ← bytes, ← bytes)
    pure (out do S.decrypt d (← S.parse C) I₁ I₂)) ++
  onDomain "ecies-parse" (fun T => do
    let some (R, EM, D) := (← ecies T).parse (← bytes) | pure [.fail]
    pure [.bytes R, .bytes EM, .bytes D]) ++
  -- The keying data, then the result of wrapping the last argument and of unwrapping it.
  onDomain "agree-dh" (fun {K} T => do
    let A := agreeDH T (ANSI_X9_63_KDF (← pick hashes)) (← flag) (← interval _) (← point K) (← bytes)
    let (l, S, C) := (← nat, ← pick wraps, ← bytes)
    pure (out ((A l).map (·.toList)) ++ out (wrapKey A S C) ++ out (unwrapKey A S C))) ++
  onDomain "agree-mqv" (fun {K} T => do
    let H ← pick hashes
    let (U₁, U₂) := (generateKeyPair T (← interval _), generateKeyPair T (← interval _))
    pure (out ((agreeMQV T (ANSI_X9_63_KDF H) U₁ U₂ (← point K) (← point K) (← bytes) (← nat)).map (·.toList)))) ++
  onDomain "second-key" (fun {K} _ => do
    let (Q₁, Q₂) := (← point K, ← point K); pure (showPoint (secondKey Q₁ none) ++ showPoint (secondKey Q₁ (some Q₂)))) ++
  onDomain "select-point" (fun T => do pure (decoded (← selectPoint (← bytes) (← pick hashes) T.toCurve T.h))) ++
  onDomain "select-point-from" (fun T => do
    pure (decoded (← selectPoint (← bytes) (← pick hashes) T.toCurve T.h (← nat)))) ++
  onDomain "from-seed" (fun T => do
    let (S, H) := (← bytes, ← pick hashes)
    pure [truth (CurveFromSeed S H T.toCurve), truth (PointFromSeed S H T), truth (RecommendedSelection S H T)]) ++
  onDomain "ecies-mode" (fun T => do pure [truth (← ecies T).RecommendedMode]) ++
  onDomain "key-pair" (fun {K} T => do pure [truth (PermittedKeyPair T ⟨← interval _, ← point K⟩)]) ++
  onDomain "valid-domain" (fun T => do pure [truth (PermittedDomain (← primality) (← level) T)]) ++
  onDomain "valid-keys" (fun {K} T => do
    let (Q₁, Q₂) := (← point K, ← point K)
    pure [truth (PermittedPublicKey T Q₁), truth (RecommendedPublicKey T false Q₁),
      truth (RecommendedPublicKey T true Q₁), truth (RecommendedPublicKeys T Q₁ Q₂)]) ++
  onDomain "recoverable" (fun T => do pure [truth (uniquelyRecoverable T (← nat))]) ++
  -- The signature is in the last two octets, as in self-sign.
  onDomain "self-signed" (fun {K} T => do
    let extract (M : Bytes) : Option (Nat × Nat) := match M.reverse with | s :: r :: _ => (r.toNat, s.toNat) | _ => none
    pure [truth (SelfSigned T (← pick hashes) extract (← bytes) (← point K) (← bytes))]) ++
  onDomain "generated" (fun {K} T => do
    let (test, t, card, r₁, r₂) := (← primality, ← level, ← nat, ← nat, ← nat)
    match (dependent := true) K, T with
    | Fq.prime _, T => pure [truth (generatedPrime test t T card r₁ r₂)]
    | Fq.binary .., T => pure [truth (generatedBinary test t T card r₁ r₂)]) ++ [
  op "clog2" do pure [.int (clog2 (← nat))],
  op "table1" (pure (table1.flatMap fun (m, f) => [.int m, .int f])),
  op "table3" (pure (table3.flatMap fun (t, k, n, N, y) => [.int t, .int k, .int n, .int N, .int y])),
  op "assigned-level" do pure [(assignedLevel (← nat)).elim .fail (.int ·)],
  op "field-size" do pure [truth (RecommendedField (← field))],
  op "koblitz" do
    let Fq.binary m r odd ← field | failure
    pure [truth (Koblitz (← curve (.binary m r odd)))],
  op "bits-octets" do pure [.bytes (bitsToOctets (whole (← bits)))],
  op "octets-bits" do let M ← bytes; pure [.bits (octetsToBits (whole M)), .int (octetsToInteger M)],
  op "integer-octets" do
    let (x, l) := (← nat, ← nat)
    if h : _ then pure [.bytes (integerToOctets x l h)] else failure,
  op "element-octets" do let a ← elem (← field); pure [.bytes (elementToOctets a), .int (elementToInteger a)],
  op "octets-element" do let K ← field; pure (outElem (octetsToElement K (← octets _))),
  op "hash" do let H ← pick hashes; pure (.int H.B :: .int H.max :: out ((hash H (← bytes)).map (·.toList))),
  op "sizes" do let (t, m) := (← level, ← nat); pure [.int (primeSize t), truth (binarySize t m)],
  op "level" do pure [truth ((level [← value]).isSome)],
  op "large-factor" do let test ← primality; pure [truth (largeFactor test (← nat) (← nat) (← nat))],
  op "cofactor" do pure [.int (cofactor (← nat) (← nat))],
  op "validate-prime" do
    let (test, t) := (← primality, ← level)
    let (p + 1) ← nat | failure
    let (a, b, x, y) := (← nat, ← nat, ← nat, ← nat)
    let (n + 1) ← nat | failure
    pure [truth (validatePrime test t (p + 1) a b x y (n + 1) (← nat))],
  op "validate-binary" do
    let (test, t, m, f, a, b, x, y) := (← primality, ← level, ← nat, ← nat, ← nat, ← nat, ← nat, ← nat)
    let (n + 1) ← nat | failure
    pure [truth (validateBinary test t m f a b x y (n + 1) (← nat))],
  -- Over a prime field this gives the smaller of the two roots.
  op "select-curve" do
    let (S, K, H) := (← bytes, ← field, ← pick hashes)
    let b := (selectCurve S K H (← elem K)).map Fq.val
    pure [b.elim .fail fun b => .int (if K.q % 2 = 1 then min b (K.q - b) else b : Nat)],
  op "coefficient" do
    let K ← field
    let b := (coefficient (← elem K) (← elem K)).map Fq.val
    pure [b.elim .fail fun b => .int (if K.q % 2 = 1 then min b (K.q - b) else b : Nat)],
  op "kdf" do
    let (H, Z, l, I) := (← pick hashes, ← bytes, ← nat, ← bytes)
    pure (out ((ANSI_X9_63_KDF H Z l I).map (·.toList))),
  op "tag" do let S ← pick macs; pure (out ((S.tag (← octets _) (← bytes)).map (·.toList))),
  op "tags" do
    let S ← pick macs
    let (C, K, M) := (← octets _, ← octets _, ← bytes)
    pure (out ((messageTag S C M).map (·.toList)) ++ out ((recipientTag S C K M).map (·.toList))),
  op "hash-bound" do let (H, t) := (← pick hashes, ← nat); pure [truth (PermittedHash H t true), truth (PermittedHash H t false)],
  op "shared-info" do pure [truth (RecommendedSharedInfo (← bytes))],
  op "hash-level" do pure [truth (RecommendedHash (← pick hashes) (← level))],
  op "lifetime" do let (y, t) := (← nat, ← level); pure [truth (PermittedLevel y t), truth (RecommendedLevel y t)],
  op "suffix-free" do pure [truth (SuffixFree (← (← get).mapM fun _ => bytes))],
  op "check" do let S ← pick macs; pure [truth (S.check (← octets _) (← bytes) (← bytes))],
  op "encrypt" do let (S, M) := (← pick encs, ← bytes); pure (out (S.encrypt M (← octets _))),
  op "decrypt" do let (S, C) := (← pick encs, ← bytes); pure (out (S.decrypt C (← octets _))),
  op "wrap" do let S ← pick wraps; pure (out (S.wrap (← octets _) (← bytes))),
  op "unwrap" do let S ← pick wraps; pure (out (S.unwrap (← octets _) (← bytes))),
  op "random" do
    let (n + 2) ← nat | failure
    let m ← nat
    -- After the last argument the generator fails.
    modify (· ++ [.fail])
    let draw ← draws do match ← value with | .bits B => some <$> vector? m B | _ => pure none
    have : NeZero (n + 2 - 1) := ⟨by omega⟩
    if h : _ then pure [(← randomNumber (n + 2) m draw (h := h)).elim .fail fun k => .int k.val] else pure [.bits []]]

end Run.Sec1
