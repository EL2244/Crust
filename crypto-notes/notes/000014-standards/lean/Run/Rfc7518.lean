import Run.Rfc7516

/-! Values are written as in `Run.Rfc7515`, and algorithms by their names. -/
namespace Run.Rfc7518
open Standards Standards.Rfc7515 Standards.Rfc7518 Run.Domain Run.Rfc4648 Run.Rfc7515

def vector (n : Nat) : Reader (Vector Byte n) := do vector? n (← bytes)
def composite : Reader AES_CBC_HMAC_SHA2 := do
  [("A128CBC-HS256", AES_128_CBC_HMAC_SHA_256), ("A192CBC-HS384", AES_192_CBC_HMAC_SHA_384),
    ("A256CBC-HS512", AES_256_CBC_HMAC_SHA_512)].lookup (← text)

/-- The shared secret itself in the place of a derived key. -/
def secret (agreement : ECDH_ES.Agreement) (epk : Object) (n : Nat) : Option Bytes :=
  (bytesOfBitsMsb · |>.toList) <$> agreement epk (L := 8 * n) fun Z => vector? _ (bitsOfBytesMsb Z)

/-- SHA-512 as if it admitted only short messages. -/
def short (max : Nat) (h : 128 + 64 < max ∧ max ≤ 2 ^ 125) : Hash :=
  ⟨128, 64, max, fun M _ => Fips180.SHA512.bytes M (by simp only; omega), by omega⟩

instance (a) : Decidable (PBES2.RecommendedCount a) := by unfold PBES2.RecommendedCount; infer_instance
instance (a b) : Decidable (PBES2.RecommendedPassword a b) := by unfold PBES2.RecommendedPassword; infer_instance
instance (a) : Decidable (AES_GCM.PermittedIVs a) := by
  unfold AES_GCM.PermittedIVs Sp80038d.PermittedInvocations; infer_instance
instance (a) : Decidable (RSA.RecommendedOthers a) := by unfold RSA.RecommendedOthers; infer_instance
instance (a b) : Decidable (oct.RecommendedAlg a b) := by unfold oct.RecommendedAlg; infer_instance
instance (a : List Bytes) : Decidable (ECDH_ES.PermittedEphemeral a) := by
  unfold ECDH_ES.PermittedEphemeral; infer_instance
instance (a) : Decidable (ECDH_ES.RecommendedEpk a) := by unfold ECDH_ES.RecommendedEpk; infer_instance
instance (a) : Decidable (ECDH_ES.RecommendedParties a) := by unfold ECDH_ES.RecommendedParties; infer_instance
instance (a) : Decidable (PBES2.PermittedSalts a) := by unfold PBES2.PermittedSalts; infer_instance
instance (a) : Decidable (RecommendedKeyMaterial a) := by unfold RecommendedKeyMaterial; infer_instance
instance (a b) : Decidable (RSA.PermittedOth a b) := by unfold RSA.PermittedOth; infer_instance
instance (a b) : Decidable (RSA.PermittedUse a b) := by unfold RSA.PermittedUse; infer_instance
instance (a) : Decidable (PermittedRegistry a) := by unfold PermittedRegistry; infer_instance
instance (a) : Decidable (PermittedName a) := by unfold PermittedName; infer_instance
instance (a b c) : Decidable (PermittedLocations a b c) := by unfold PermittedLocations; infer_instance
instance (a b) : Decidable (PermittedLevel a b) := by unfold PermittedLevel; infer_instance
instance (a b) : Decidable (RecommendedNewPiece a b) := by unfold RecommendedNewPiece; infer_instance
instance (a b) : Decidable (PBES2.IdealPassword a b) := by unfold PBES2.IdealPassword; infer_instance

def showPairs (l : List (String × String)) : List Value := l.map fun (a, b) => showText s!"{a} {b}"
def showLists (l : List (String × List String)) : List Value := showPairs (l.map fun (a, b) => (a, " ".intercalate b))

def ops : List Op := Rfc7516.ops ++ [
  op "RecommendedCount" do pure [truth (PBES2.RecommendedCount (← nat))],
  op "RecommendedPassword" do pure [truth (PBES2.RecommendedPassword (← text) (← nat))],
  op "PermittedIVs" do pure [truth (AES_GCM.PermittedIVs (← list (vector 12)))],
  op "RecommendedOthers" do pure [truth (RSA.RecommendedOthers (← object))],
  op "RecommendedAlg" do pure [truth (oct.RecommendedAlg (← flag) (← object))],
  op "PermittedEphemeral" do pure [truth (ECDH_ES.PermittedEphemeral (← list bytes))],
  op "RecommendedEpk" do pure [truth (ECDH_ES.RecommendedEpk (← object))],
  op "RecommendedParties" do pure [truth (ECDH_ES.RecommendedParties (← object))],
  op "PermittedSalts" do pure [truth (PBES2.PermittedSalts (← list bytes))],
  op "RecommendedKeyMaterial" do pure [truth (RecommendedKeyMaterial (← list (list bytes)))],
  op "PermittedOth" do pure [truth (RSA.PermittedOth (← nat) (← object))],
  op "PermittedUse" do pure [truth (RSA.PermittedUse (← flag) (← object))],
  op "PermittedRegistry" do pure [truth (PermittedRegistry (← list do pure (← text, ← list text)))],
  op "PermittedName" do pure [truth (PermittedName (← text))],
  op "PermittedLocations" do pure [truth (PermittedLocations (← flag) (← list text) (← list text))],
  op "PermittedLevel" do pure [truth (PermittedLevel (← flag) (← text))],
  op "RecommendedNewPiece" do pure [truth (RecommendedNewPiece (← list (list bytes)) (← list bytes))],
  op "IdealPassword" do
    let .PBES2 _ a ← JWE.algorithms.lookup (← text) | failure
    pure [truth (PBES2.IdealPassword a (← nat))],
  op "requirements" do
    pure (showPairs (JWS.requirements ++ JWE.requirements ++ encryptions.requirements ++ kty.requirements ++ Crv.requirements)),
  op "parameters" do pure ((← JWE.algorithms.lookup (← text)).parameters.map showText),
  op "classes" do pure (showLists (publicParameters ++ privateParameters)),
  op "validateAmong" do
    pure [truth (validateAmong ((← maybe object) >>= Public.ofJWK) (← list text) (← text) (← bytes) (← bytes))],
  op "Base64urlUInt" do pure [showText (Base64urlUInt (← nat))],
  op "Base64urlUInt.decode" do pure (result (Base64urlUInt.decode (← text)) fun x => [.int x]),
  -- The key in a JWK, written again.
  op "Public" do pure (result (Public.ofJWK (← object)) fun K => [showJson (.object K.toJWK)]),
  op "Private" do
    pure (result (Private.ofJWK (← object)) fun K => [showJson (.object K.toJWK), showJson (.object K.public.toJWK)]),
  op "sign" do pure (one (← (← signer) (← text) (← bytes))),
  op "validate" do pure [truth (validate ((← maybe object) >>= Public.ofJWK) (← flag) (← text) (← bytes) (← bytes))],
  op "HMAC.validateEncoded" do
    let some (.HMAC H) := JWS.algorithms.lookup (← text) | failure
    pure [truth (HMAC.validateEncoded H (← bytes) (← bytes) (← text))],
  op "HMAC.short" do
    let max ← nat
    if h : _ then pure (one (Vector.toList <$> HMAC.sign (short max h) (← bytes) (← bytes))) else failure,
  -- With the first eight octets of SHA-256, for messages of fewer than 256 bits.
  op "ECDSA.short" do
    let .EC crv Q d ← Private.ofJWK (← object) | failure
    let H : Fips186.HashFunction := { B := 8, L := 8, Hash M _ := first 64 (Fips180.SHA256 M) }
    let (k, M, signature) := (← nat, ← bytes, ← bytes)
    pure (one (Vector.toList <$> (← ECDSA.sign crv H d (fun _ => scalar k crv) M)) ++
      [truth (ECDSA.validate crv H Q M signature)]),
  op "RSA.large" do pure [truth (RSA.large (← nat))],
  -- The CEK and the JWE Encrypted Key for a header.
  op "encryptKey" do
    let (K, header, CEK, n) := (← Rfc7516.producer, ← object, ← bytes, ← nat)
    pure (result (alg header >>= (K header · n) >>= Rfc7516.encryptKey (sized n CEK)) fun (a, b) => [.bytes a, .bytes b]),
  op "decryptKey" do
    let (K, header, encrypted, n) := (← object, ← object, ← bytes, ← nat)
    pure (one (Vector.toList <$> do
      Rfc7516.decryptKey none encrypted (← decryptKey (← Private.ofJWK K) header (← alg header) n))),
  -- Whether a CEK of zeros is substituted for an empty JWE Encrypted Key.
  op "substituted" do
    let (K, header) := (← object, ← object)
    pure [truth (do
      Rfc7516.decryptKey (some (.replicate 16 0)) [] (← decryptKey (← Private.ofJWK K) header (← alg header) 16)).isSome],
  op "Z" do
    let (jwk, epk) := (← object, ← object)
    pure (one do
      let .EC crv _ d ← Private.ofJWK jwk | none
      secret (ECDH_ES.recipient crv d) epk crv.octets),
  op "OtherInfo" do pure (result (ECDH_ES.OtherInfo (← object) (← text) (← nat)) fun b => [.bits b]),
  op "ConcatKDF" do
    let L ← nat
    pure (result (ECDH_ES.ConcatKDF L (← bits) (← bytes)) fun b => [.bits b]),
  op "PBES2.salt" do pure (one (PBES2.salt (← object) (← text))),
  op "PBES2.count" do pure (result (PBES2.count (← object)) fun c => [.int c.val]),
  op "PBES2.password" do pure [.bytes (PBES2.password (← text))],
  op "keys" do
    let X ← composite
    let (MAC_KEY, ENC_KEY) := X.keys (← vector _)
    pure [.bytes MAC_KEY, .bytes ENC_KEY],
  op "AL" do
    let A ← bytes
    if h : _ then pure [.bytes (AES_CBC_HMAC_SHA2.AL A h)] else failure,
  op "M" do
    let X ← composite
    pure (one (Vector.toList <$> X.M (← vector _) (← bytes) (← vector _) (← bytes))),
  -- AES-256 and SHA-512, for messages of fewer than max bytes and other lengths of MAC key and tag.
  op "generic" do
    let (max, MAC_KEY_LEN, T_LEN) := (← nat, ← nat, ← nat)
    if h : _ ∧ T_LEN ≤ 64 ∧ MAC_KEY_LEN ≤ 64 then
      let X : AES_CBC_HMAC_SHA2 := ⟨32, MAC_KEY_LEN, T_LEN, short max h.1, Rfc8018.AES256_CBC_Pad, fun _ => rfl, h.2⟩
      let (K, IV, A, P, E, T) := (← vector _, ← vector _, ← bytes, ← bytes, ← bytes, ← bytes)
      pure (result (X.encrypt K IV A P) (fun (E, T) => [.bytes E, .bytes T]) ++ one (X.decrypt K IV A E T))
    else failure,
  op "identifier" do
    pure (result ((JWS.identifiers ++ JWE.identifiers ++ encryptions.identifiers).lookup (← text))
      (·.map fun n : Nat => .int n)),
  op "encrypt" do
    let E ← encryptions.lookup (← text)
    pure (result (E.encrypt (← vector _) (← vector _) (← bytes) (← bytes)) fun (C, T) => [.bytes C, .bytes T]),
  op "decrypt" do
    let E ← encryptions.lookup (← text)
    pure (one (E.decrypt (← vector _) (← vector _) (← bytes) (← bytes) (← bytes)))]

end Run.Rfc7518
