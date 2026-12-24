import Run.Sp800186Second
import Standards.Sec1Second

/-! A field is given as `0 p` or `m r`, a curve as the field and `a b`, and domain parameters as the curve and
`x_G y_G n h`. Field elements are the integers of 2.3.9, the point `O` is `fail` and a refusal is `b0`. Hash functions
and schemes are given by numbers. Each name begins with `second.`. -/
namespace Run.Sec1Second
open Standards Standards.Sec1Second Run.Sp800186Second

def field : Value → Value → Option Field
  | .int 0, .int (.ofNat (p + 1)) => some (.prime (p + 1) inferInstance)
  | .int (.ofNat (m + 1)), .int (.ofNat r) => if h : _ then some (.binary (m + 1) inferInstance (.ofNat _ r) h) else none
  | _, _ => none

def element (K : Field) : Value → Option K.Element | .int x => integerToElement K x | _ => none
def elem {K : Field} (x : K.Element) : Value := .int (elementToInteger K x)
def point {K : Field} (P : K.Point) : List Value := pointWith elem P
def affine (K : Field) (x y : Value) : Option K.Affine := do some (← element K x, ← element K y)
def secret (n : Nat) : Value → Option (Secret n)
  | .int (.ofNat d) => if h : _ then some ⟨d, h⟩ else none
  | _ => none
def flag (v : Value) : Bool := v == .bits [1]
def bytes? {α : Type} (f : α → Bytes) (x : Option α) : Option (List Value) := some (accepted (fun x => [.bytes (f x)]) x)
def der (v : X690.Value) : Option (List Value) := do some [.bytes (← v.encode)]
def optional : Value → Option Bytes | .bytes x => some x | _ => none

abbrev Rest := List Value → Option (List Value)

def fieldOp (name : String) (f : Field → Rest) : Op :=
  (name, fun | k :: l :: rest => do f (← field k l) rest | _ => none)
def curveOp (name : String) (f : {K : Field} → Curve K → Rest) : Op :=
  fieldOp name fun K => fun | a :: b :: rest => do f ⟨← element K a, ← element K b⟩ rest | _ => none
def domainOp (name : String) (f : Domain → Rest) : Op :=
  curveOp name fun {K} E => fun
    | x :: y :: .int (.ofNat (n + 1)) :: .int (.ofNat h) :: rest => do f { K, E, G := ← affine K x y, n := n + 1, h } rest
    | _ => none

/-- A number above 1000 stands for SHA-1 with its limit lowered to the excess. -/
def hash? : Value → Option Hash
  | .int 160 => supportedHashes[0]? | .int 224 => supportedHashes[1]? | .int 256 => supportedHashes[2]?
  | .int 384 => supportedHashes[3]? | .int 512 => supportedHashes[4]?
  | .int (.ofNat n) =>
    if h : 1084 < n ∧ n < 2000 then
      some ⟨64, 20, n - 1000, fun M h => Fips180.SHA1.bytes M (by show _ < 2 ^ 61; omega), by omega⟩
    else none
  | _ => none

def index {α : Type} (l : List α) : Value → Option α | .int (.ofNat i) => l[i]? | _ => none
def mac? := index [HMAC_SHA_1_160, HMAC_SHA_1_80, HMAC_SHA_224_112, HMAC_SHA_224_224, HMAC_SHA_256_128, HMAC_SHA_256_256,
  HMAC_SHA_384_192, HMAC_SHA_384_384, HMAC_SHA_512_256, HMAC_SHA_512_512, CMAC_AES_128, CMAC_AES_192, CMAC_AES_256]
def enc? := index [XOR, AES_128_CBC, AES_192_CBC, AES_256_CBC, AES_128_CTR, AES_192_CTR, AES_256_CTR]
def wrap? := index [AESWrap 4, AESWrap 6, AESWrap 8]

/-- The keys in order, the last of them repeated. -/
def keys (n : Nat) (ks : List Value) : Option (Nat → Secret n) := do
  let ks ← ks.mapM (secret n)
  let last ← ks.getLast?
  some (ks.getD · last)

def ecies (name : String) (f : ECIES → Rest) : Op :=
  domainOp name fun T => fun
    | H :: mac :: enc :: cofactor :: compression :: backwards :: rest => do
      f ⟨X963KDF (← hash? H), ← mac? mac, ← enc? enc, flag cofactor, T, flag compression, flag backwards⟩ rest
    | _ => none

def domainParameters : Value → ASN1.ECDomainParameters
  | .bytes x => .specified (.octetString x)
  | .int (.ofNat n) => .named [1, 3, 132, 0, n]
  | _ => .implicitCA

open ASN1 in
def identifiers : List X690.OID := [ansi_X9_62, id_fieldType, prime_field, characteristic_two_field, id_characteristic_two_basis,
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
  aes128_key_wrap, aes192_key_wrap, aes256_key_wrap]

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) [
  ("ceilLog2", fun | [.int (.ofNat n)] => some [.int (ceilLog2 n)] | _ => none),
  ("sizes", fun
    | [] => some ((Field.primeSizes ++ Field.binarySizes.flatMap fun m => m :: Field.reductionPolynomials m).map fun n : Nat => .int n)
    | _ => none),
  ("bitsToOctets", fun | [.bits B] => some [.bytes (bitsToOctets (whole B))] | _ => none),
  ("octets", fun | [.bytes M] => some [.bits (octetsToBits (whole M)), .int (octetsToInteger M)] | _ => none),
  ("integerToOctets", fun
    | [.int (.ofNat x), .int (.ofNat n)] => if h : _ then some [.bytes (integerToOctets x n h)] else some [.fail]
    | _ => none),
  fieldOp "elementToOctets" fun K => fun | [a] => do some [.bytes (elementToOctets K (← element K a))] | _ => none,
  fieldOp "octetsToElement" fun K => fun
    | [.bytes M] => do some [(octetsToElement K (← vector? _ M)).elim .fail elem]
    | _ => none,
  fieldOp "pointToOctets" fun K => fun
    | [.fail] => some [.bytes (pointToOctets K true none), .bytes (pointToOctets K false none)]
    | [x, y] => do let P ← affine K x y; some [.bytes (pointToOctets K true P), .bytes (pointToOctets K false P)]
    | _ => none,
  curveOp "octetsToPoint" fun E => fun | [.bytes M] => some (accepted point (octetsToPoint E M)) | _ => none,
  curveOp "group" fun {K} E => fun
    | [x₁, y₁, x₂, y₂, .int (.ofNat k)] => do
      let (P, Q) := (← affine K x₁ y₁, ← affine K x₂ y₂)
      some ([E.add P Q, E.add P P, E.add P (Curve.neg P), E.add P none, E.add none Q, E.add none none, Curve.neg P,
        Curve.neg none, E.mul k P].flatMap point ++ [.bits [E.equation P]])
    | _ => none,
  ("hash", fun | [H, .bytes M] => do bytes? (·.toList) (hash (← hash? H) M) | _ => none),
  ("hashmaxlen", fun | [H] => do let H ← hash? H; some [.int H.L, .int (hashmaxlen H)] | _ => none),
  ("levels", fun
    | [.int (.ofNat t), .int (.ofNat m)] =>
      if h : Level t then some [.int (primeSize t h), .bits [binarySize t m h]] else some [.fail]
    | _ => none),
  ("hasseCofactor", fun | [.int (.ofNat q), .int (.ofNat (n + 1))] => some [.int (hasseCofactor q (n + 1))] | _ => none),
  ("largeFactor", fun args => do
    let [n, k, r] ← nats args | none
    some [.bits [largeFactor prime n k r]]),
  domainOp "orders" fun T => fun | [.int (.ofNat card)] => some [.bits [T.orders prime card]] | _ => none,
  ("validatePrime", fun
    | [.int (.ofNat t), .int (.ofNat p), .int a, .int b, .int x, .int y, .int (.ofNat n), .int (.ofNat h)] =>
      if ht : _ then some [.bits [validatePrime prime t p a b x y n h ht]] else none
    | _ => none),
  ("validateBinary", fun args => do
    let [t, m, f, a, b, x, y, n, h] ← nats args | none
    if ht : _ then some [.bits [validateBinary prime t m f a b x y n h ht]] else none),
  -- The test of primality also accepts the numbers after the two factors.
  domainOp "generated" fun T args => do
    let t :: card :: r₁ :: r₂ :: primes ← nats args | none
    let prime n := prime n || primes.contains n
    if ht : Level t then
      match T with
      | { K := .prime p _, E, G, n, h, nonzero := _ } => some [.bits [generatedPrime prime t p E.a E.b G n h card r₁ r₂ ht]]
      | { K := .binary m _ r odd, E, G, n, h, nonzero := _ } =>
        some [.bits [generatedBinary prime t m r odd E.a E.b G n h card r₁ r₂ ht]]
    else none,
  fieldOp "seedElement" fun K => fun
    | [H, .bytes S] => do some [(seedElement K (← hash? H) (whole S)).elim .fail elem]
    | _ => none,
  -- Over a prime field the lesser root is given.
  fieldOp "curveSelection" fun K => fun
    | [H, .bytes S, a] => do
      some [(curveSelection K (← hash? H) (whole S) (← element K a)).elim .fail fun b =>
        let b := elementToInteger K b
        .int (if K.q % 2 = 0 then b else min b (K.q - b))]
    | _ => none,
  curveOp "pointSelection" fun E => fun
    | [H, .bytes S, .int (.ofNat h)] => do accepted point (← pointSelection (← hash? H) S E h)
    | _ => none,
  domainOp "keyPair" fun T => fun | [d] => do point (T.keyPair (← secret _ d)).2 | _ => none,
  domainOp "validation" fun T Q => do accepted (point ∘ some) (T.validation (← raw Q)),
  domainOp "partialValidation" fun T Q => do accepted (point ∘ some) (T.partialValidation (← raw Q)),
  domainOp "diffieHellman" fun T => fun
    | [cofactor, d, x, y] => do some [(T.primitive (flag cofactor) (← secret _ d) (← affine _ x y)).elim .fail elem]
    | _ => none,
  -- The public key is decoded and validated first.
  domainOp "diffieHellman-octets" fun T => fun
    | [d, .bytes Q] => do
      let d ← secret _ d
      bytes? (·.toList) do
        let (x, y) ← (← octetsToPoint T.E Q)
        ECDH.agree (fun Z n _ => vector? n Z) false T d
          (← T.validation (some (elementToInteger _ x, elementToInteger _ y))) T.K.mlen []
    | _ => none,
  domainOp "associate" fun T => fun | [x, y] => do some [.int (T.associate (← affine _ x y))] | _ => none,
  domainOp "MQV" fun T => fun
    | [d₁, d₂, x, y, x₁, y₁, x₂, y₂] => do
      some [(T.MQV (← secret _ d₁) (← secret _ d₂) (← affine _ x y) (← affine _ x₁ y₁) (← affine _ x₂ y₂)).elim .fail elem]
    | _ => none,
  ("X963KDF", fun
    | [H, .bytes Z, .int (.ofNat n), .bytes I] => do bytes? (·.toList) (X963KDF (← hash? H) Z n I)
    | _ => none),
  ("tagging", fun
    | [S, .bytes K, .bytes M] => do let S ← mac? S; bytes? (·.toList) (S.tagging (← vector? _ K) M)
    | _ => none),
  ("checking", fun
    | [S, .bytes K, .bytes M, .bytes D] => do let S ← mac? S; some [.bits [S.checking (← vector? _ K) M D]]
    | _ => none),
  ("encryption", fun | [S, .bytes K, .bytes M] => do let S ← enc? S; bytes? id (S.encryption M (← vector? _ K)) | _ => none),
  ("decryption", fun | [S, .bytes K, .bytes C] => do let S ← enc? S; bytes? id (S.decryption C (← vector? _ K)) | _ => none),
  ("wrapping", fun | [S, .bytes K, .bytes C] => do let S ← wrap? S; bytes? id (S.wrapping (← vector? _ K) C) | _ => none),
  ("unwrapping", fun | [S, .bytes K, .bytes W] => do let S ← wrap? S; bytes? id (S.unwrapping (← vector? _ K) W) | _ => none),
  ("randomNumber", fun
    | .int (.ofNat n) :: .int (.ofNat m) :: Bs => do
      let B (i : Nat) : Option (Vector Bool m) := match Bs[i]? with | some (.bits B) => vector? m B | _ => none
      if h : _ then some [(← randomNumber n m B h).elim .fail (.int ·.val)] else some [.bits [0]]
    | _ => none),
  domainOp "messageInteger" fun T => fun
    | [H, .bytes M] => do some [(ECDSA.messageInteger T (← hash? H) M).elim .fail (.int ·)]
    | _ => none,
  -- The criterion is that the given number divides r.
  domainOp "sign" fun T => fun
    | H :: d :: .bytes M :: .int (.ofNat c) :: ks => do
      accepted (fun (r, s) => [.int r, .int s]) (← ECDSA.sign T (← hash? H) (← secret _ d) M (← keys _ ks) (c ∣ ·))
    | _ => none,
  domainOp "verify" fun T => fun
    | [H, x, y, .bytes M, .int r, .int s] => do some [.bits [ECDSA.verify T (← hash? H) (← affine _ x y) M r s]]
    | _ => none,
  domainOp "alternativeVerify" fun T => fun
    | [H, d, .bytes M, .int r, .int s] => do some [.bits [ECDSA.alternativeVerify T (← hash? H) (← secret _ d) M r s]]
    | _ => none,
  -- A key is authentic if its x-coordinate is the given number.
  domainOp "recover" fun T => fun
    | [H, x, .bytes M, r, s] => do
      accepted point (ECDSA.recover T (← hash? H) (fun Q => (point Q).head? == some x) M (← secret _ r) (← secret _ s))
    | _ => none,
  domainOp "selfSign" fun T => fun
    | H :: .bytes I :: s :: ks => do
      let form (I : Bytes) (r s : Nat) := I ++ X690.unsigned r ++ X690.unsigned s
      accepted (fun (d, Q, M) => .int d.val :: point Q ++ [.bytes M])
        (← ECDSA.selfSign T (← hash? H) form I (← keys _ ks) (← secret _ s))
    | _ => none,
  ecies "encrypt" fun S => fun
    | [x, y, .bytes M, .bytes I₁, .bytes I₂, k] => do
      bytes? S.concatenate (S.encrypt (← affine _ x y) M I₁ I₂ (← secret _ k))
    | _ => none,
  ecies "decrypt" fun S => fun
    | [d, .bytes C, .bytes I₁, .bytes I₂] => do bytes? id (S.decryptOctets (← secret _ d) C I₁ I₂)
    | [d, .bytes R, .bytes EM, .bytes D, .bytes I₁, .bytes I₂] => do bytes? id (S.decrypt (← secret _ d) (R, EM, D) I₁ I₂)
    | _ => none,
  domainOp "ECDH" fun T => fun
    | [H, cofactor, d, x, y, .int (.ofNat n), .bytes I] => do
      bytes? (·.toList) (ECDH.agree (X963KDF (← hash? H)) (flag cofactor) T (← secret _ d) (← affine _ x y) n I)
    | _ => none,
  domainOp "ECMQV" fun T => fun
    | [H, d₁, d₂, x, y, x₁, y₁, x₂, y₂, .int (.ofNat n), .bytes I] => do
      bytes? (·.toList) (ECMQV.agree (X963KDF (← hash? H)) T (← secret _ d₁) (← secret _ d₂) (← affine _ x y)
        (← affine _ x₁ y₁) (← affine _ x₂ y₂) n I)
    | _ => none,
  domainOp "transport" fun T => fun
    | [H, S, d, x, y, .bytes C, .bytes W] => do
      let (H, S, d, Q) := (← hash? H, ← wrap? S, ← secret T.n d, ← affine T.K x y)
      let agree n := ECDH.agree (X963KDF H) false T d Q n []
      some ((← bytes? id (S.transport agree C)) ++ (← bytes? id (S.receive agree W)))
    | _ => none,
  ("identifier", fun | [i] => do der (.oid (← index identifiers i)) | _ => none),
  fieldOp "FieldID" fun K _ => (ASN1.FieldID K).elim (some [.fail]) der,
  domainOp "SpecifiedECDomain" fun T => fun
    | [.int (.ofNat version), compression, seed, cofactor, H] => do
      let hash := if flag H then some (ASN1.AlgorithmIdentifier ASN1.sha_1) else none
      if h : _ then der (← ASN1.SpecifiedECDomain version T (flag compression) ((optional seed).map bitsOfBytesMsb)
        (flag cofactor) hash h) else some [.fail]
    | _ => none,
  fieldOp "SubjectPublicKeyInfo" fun K => fun
    | [curve, compression, x, y] => do
      der (ASN1.SubjectPublicKeyInfo ASN1.id_ecPublicKey (domainParameters curve).value K (flag compression) (← affine K x y))
    | _ => none,
  domainOp "ECPrivateKey" fun T => fun
    | [d, curve] => do der (ASN1.ECPrivateKey T.n (← secret _ d) (some (domainParameters curve)) none)
    | [d] => do der (ASN1.ECPrivateKey T.n (← secret _ d) none none)
    | [d, curve, x, y] => do
      der (ASN1.ECPrivateKey T.n (← secret _ d) (some (domainParameters curve))
        (some (ASN1.subjectPublicKey T.K false (← affine T.K x y))))
    | _ => none,
  ("ECDSA-Signature", fun
    | [.int r, .int s] => der (ASN1.ECDSA_Signature.two_ints_plus (ASN1.ECDSA_Sig_Value r s)).value
    | [.int r, .int s, .int a, .bytes y] => der (ASN1.ECDSA_Sig_Value r s a (some (.octetString y)))
    | [.bytes r, .int s] => der (ASN1.ECDSA_Signature.point_int (ASN1.ECDSA_Full_R (.octetString r) s)).value
    | _ => none),
  -- The remaining types, on octet strings in the place of their components.
  ("syntax", fun
    | [curve, a, b, c, d] => do
      let v (x : Value) := (optional x).map X690.Value.octetString
      let (D, l) := (domainParameters curve, [a, b, c, d].filterMap v)
      let o (x : Value) := (optional x).getD []
      (← [ASN1.ECPKRestrictions D l, ASN1.ECPKSupplements D l (.namedMultiples [1, 2] l),
        ASN1.ECPKSupplements D [] (.specifiedMultiples (l.map (7, ·))), ASN1.ECIESParameters (v a) (v b) (v c),
        ASN1.ECWKTParameters (v a) (v b), ASN1.ECIES_Ciphertext_Value (o a) (o b) (o c),
        ASN1.ASN1SharedInfo (ASN1.AlgorithmIdentifier [1, 2] (v a)) (optional a) (optional b) (optional c) (optional d),
        .sequence ([ASN1.SEC1_PDU.privateKey, .spki, .ecdsa, .ecies, .sharedinfo].map (· D.value |>.value))].mapM der).flatten
    | _ => none)]

end Run.Sec1Second
