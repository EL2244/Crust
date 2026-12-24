import Run.Rfc2104
import Standards.Rfc8017Second

/-! A private key comes last, as `n d` or as `p q dP dQ qInv` and the triplets. An object identifier is given
by its DER encoding, and a hash identifier by that and 1 or 0 for parameters present or absent. A condition gives
1 or 0. Each name begins with `second.`. -/
namespace Run.Rfc8017Second
open Standards Standards.Rfc8017Second Rfc2104

def int? : Value → Option Int | .int i => some i | _ => none
def nat? : Value → Option Nat | .int (.ofNat n) => some n | _ => none
def pos? (v : Value) : Option Positive := do positive (← int? v)

def triples {α : Type} : List α → Option (List (α × α × α))
  | [] => some []
  | a :: b :: c :: rest => ((a, b, c) :: ·) <$> triples rest
  | _ => none

def key? (args : List Value) : Option PrivateKey := do
  match ← args.mapM pos? with
  | [n, d] => some (.first n d)
  | p :: q :: dP :: dQ :: qInv :: rest =>
    some (.second ⟨p, q, dP, dQ, qInv, (← triples rest).map fun (r, d, t) => ⟨r, d, t⟩⟩)
  | _ => none

def public? (n e : Value) : Option PublicKey := do some ⟨← pos? n, ← pos? e⟩

def nats (xs : List Nat) : List Value := xs.map fun x : Nat => .int x
def showKey : PrivateKey → List Value
  | .first n d => nats [n, d]
  | .second K => nats ([K.p, K.q, K.dP, K.dQ, K.qInv].map (·.val) ++ K.triplets.flatMap fun T => [T.r.val, T.d, T.t])

def orFail {α : Type} (x : Option α) (f : α → List Value) : Option (List Value) := some (x.elim [.fail] f)
def nat (x : Option Nat) := orFail x fun n => [.int n]
def bytes (x : Option Bytes) := orFail x fun X => [.bytes X]
def vector {n : Nat} (x : Option (Vector Byte n)) := bytes (x.map (·.toList))
def truth (p : Prop) [Decidable p] : Option (List Value) := some [.int (if p then 1 else 0)]

instance (P : PublicKey) (r : List Nat) : (K : PrivateKey) → Decidable (K.Fits P r)
  | .first .. | .second _ => by unfold PrivateKey.Fits; dsimp only; infer_instance

def showOID (o : OID) : Value := (DER o).elim .fail .bytes
def showHash {set : List OID} (a : HashIdentifier set) : List Value :=
  [showOID a.algorithm, .int (if a.parameters.isSome then 1 else 0)]
def showMask : MaskGenAlgorithm → List Value | .mgf1 a => showHash a
def showSource : PSourceAlgorithm → List Value | .pSpecified L => [.bytes L]
def showOAEP (a : RSAES_OAEP_params) :=
  showHash a.hashAlgorithm ++ showMask a.maskGenAlgorithm ++ showSource a.pSourceAlgorithm
def showPSS (a : RSASSA_PSS_params) :=
  showHash a.hashAlgorithm ++ showMask a.maskGenAlgorithm ++ [.int a.saltLength, .int a.trailerField]

/-- Decoding ends with a check of the encoding, so that a line which passes tests both directions. -/
def decoder (name : String) (α : Type) [Syntax α] (f : α → List Value) : Op :=
  (name, fun | [.bytes X] => orFail (decode α X) f | _ => none)

def options (Hash : Hash) (MGF : MaskGenerationFunction) : List Value :=
  [.bytes (Hash [0x61] (by have := Hash.sizes; simp; omega)), (MGF [0x61] 70).elim .fail (.bytes ·.toList)]

def digest? (X : Bytes) : Option {id // id ∈ PKCS1_v1_5DigestAlgorithms} := do
  let o ← decode OID X
  if h : _ then some ⟨o, h⟩ else none

def salt? (sLen : Nat) : Value → Option (RBG sLen)
  | .fail => some none
  | .bytes x => some <$> vector? sLen x
  | _ => none

def constants : List (String × Option Bytes) :=
  List.map (fun (s, o) => (s, DER o)) [("pkcs-1", pkcs_1), ("rsaEncryption", rsaEncryption),
    ("id-RSAES-OAEP", id_RSAES_OAEP), ("id-pSpecified", id_pSpecified), ("id-RSASSA-PSS", id_RSASSA_PSS),
    ("md2WithRSAEncryption", md2WithRSAEncryption), ("md5WithRSAEncryption", md5WithRSAEncryption),
    ("sha1WithRSAEncryption", sha1WithRSAEncryption), ("sha224WithRSAEncryption", sha224WithRSAEncryption),
    ("sha256WithRSAEncryption", sha256WithRSAEncryption), ("sha384WithRSAEncryption", sha384WithRSAEncryption),
    ("sha512WithRSAEncryption", sha512WithRSAEncryption),
    ("sha512-224WithRSAEncryption", sha512_224WithRSAEncryption),
    ("sha512-256WithRSAEncryption", sha512_256WithRSAEncryption), ("id-mgf1", id_mgf1),
    ("id-md2", id_md2), ("id-md5", id_md5), ("id-sha1", id_sha1), ("id-sha224", id_sha224), ("id-sha256", id_sha256),
    ("id-sha384", id_sha384), ("id-sha512", id_sha512), ("id-sha512-224", id_sha512_224),
    ("id-sha512-256", id_sha512_256)] ++
  [("sha1", DER sha1), ("mgf1SHA1", DER mgf1SHA1), ("pSpecifiedEmpty", DER pSpecifiedEmpty),
    ("trailerFieldBC", DER trailerFieldBC), ("rSAES-OAEP-Default-Identifier", DER rSAES_OAEP_Default_Identifier),
    ("rSASSA-PSS-Default-Identifier", DER rSASSA_PSS_Default_Identifier),
    ("RSAES-OAEP-params-defaults", DER ({} : RSAES_OAEP_params)),
    ("RSASSA-PSS-params-defaults", DER ({} : RSASSA_PSS_params))]

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) <| [
  ("lambda", fun args => do nat (lambda (← args.mapM nat?))),
  ("lengths", fun | [n] => do some (nats [bitLength (← nat? n), octetLength (← nat? n)]) | _ => none),
  ("Factors", fun | n :: r => do truth (Factors (← nat? n) (← r.mapM nat?)) | _ => none),
  ("PublicKey.Fits", fun | n :: e :: r => do truth ((← public? n e).Fits (← r.mapM nat?)) | _ => none),
  ("PrivateKey.Fits", fun
    | n :: e :: .int (.ofNat u) :: rest => do
      truth ((← key? (rest.drop u)).Fits (← public? n e) (← (rest.take u).mapM nat?))
    | _ => none),
  ("n", fun K => do nat (← key? K).n),
  ("I2OSP", fun | [x, xLen] => do vector (I2OSP (← nat? x) (← nat? xLen)) | _ => none),
  ("OS2IP", fun | [.bytes X] => nat (OS2IP X) | _ => none),
  ("RSAEP", fun | [n, e, m] => do nat (RSAEP (← public? n e) (← nat? m)) | _ => none),
  ("RSAVP1", fun | [n, e, s] => do nat (RSAVP1 (← public? n e) (← nat? s)) | _ => none),
  ("RSADP", fun | c :: K => do nat (RSADP (← key? K) (← nat? c)) | _ => none),
  ("RSASP1", fun | m :: K => do nat (RSASP1 (← key? K) (← nat? m)) | _ => none),
  ("lengthOctets", fun | [n] => do bytes (lengthOctets (← nat? n)) | _ => none),
  ("read", fun | [.bytes X] => bytes (read X >>= Value.encodeAll) | _ => none),
  decoder "INTEGER" Int fun i => [.int i],
  decoder "OID" OID fun o => nats (o.X :: o.Y :: o.arcs),
  decoder "RSAPublicKey" RSAPublicKey fun K => [.int K.modulus, .int K.publicExponent],
  decoder "RSAPublicKey.key" RSAPublicKey fun K => K.key.elim [.fail] fun P => nats [P.n, P.e],
  decoder "RSAPrivateKey" RSAPrivateKey fun K => List.map .int ([K.version, K.modulus, K.publicExponent,
    K.privateExponent, K.prime1, K.prime2, K.exponent1, K.exponent2, K.coefficient] ++
    K.infos.flatMap fun I => [I.prime, I.exponent, I.coefficient]),
  decoder "RSAPrivateKey.keys" RSAPrivateKey fun K => (K.publicKey.elim [.fail] fun P => nats [P.n, P.e]) ++
    K.firstForm.elim [.fail] showKey ++ K.secondForm.elim [.fail] showKey,
  decoder "RSAPrivateKey.Consistent" RSAPrivateKey fun K => [.int (if K.Consistent then 1 else 0)],
  decoder "HashAlgorithm" HashAlgorithm showHash,
  decoder "DigestAlgorithm" DigestAlgorithm showHash,
  decoder "MaskGenAlgorithm" MaskGenAlgorithm showMask,
  decoder "PSourceAlgorithm" PSourceAlgorithm showSource,
  decoder "TrailerField" TrailerField fun i => [.int i],
  decoder "RSAES-OAEP-params" RSAES_OAEP_params showOAEP,
  decoder "RSASSA-PSS-params" RSASSA_PSS_params showPSS,
  decoder "DigestInfo" DigestInfo fun a => showHash a.digestAlgorithm ++ [.bytes a.digest],
  decoder "PKCS1Algorithm" PKCS1Algorithm fun
    | .null o _ => [showOID o] | .RSAES_OAEP a => showOAEP a | .pSource a => .int 9 :: showSource a
    | .RSASSA_PSS a => showPSS a,
  decoder "OAEP-options" RSAES_OAEP_params fun a =>
    a.options.elim [.fail] fun (Hash, MGF, L) => options Hash MGF ++ [.bytes L],
  decoder "PSS-options" RSASSA_PSS_params fun a =>
    a.options.elim [.fail] fun (Hash, MGF, sLen) => options Hash MGF ++ [.int sLen],
  decoder "hashFunction" OID fun o =>
    (hashFunction o).elim [.fail] fun H => [.bytes (H [0x61] (by have := H.sizes; simp; omega))],
  decoder "signatureAlgorithm" OID fun o => [(signatureAlgorithms.lookup o).elim .fail showOID],
  -- The options come from encoded parameters and the key from an RSAPrivateKey, in the form 1 or 2.
  ("OAEP-DECRYPT", fun
    | [.bytes a, .bytes K, .int form, .bytes C] => do
      let (Hash, MGF, L) ← (← decode RSAES_OAEP_params a).options
      let K ← decode RSAPrivateKey K
      bytes (RSAES_OAEP_DECRYPT Hash MGF (← if form = 1 then K.firstForm else K.secondForm) C L)
    | _ => none),
  ("PSS-SIGN", fun
    | .bytes a :: .bytes M :: salt :: K => do
      let (Hash, MGF, sLen) ← (← decode RSASSA_PSS_params a).options
      vector (RSASSA_PSS_SIGN Hash MGF sLen (← key? K) M (← salt? sLen salt))
    | _ => none),
  ("PKCS1-DECRYPT", fun | .bytes C :: K => do bytes (RSAES_PKCS1_V1_5_DECRYPT (← key? K) C) | _ => none)] ++
  constants.map (fun (s, X) => (s, fun | [] => bytes X | _ => none)) ++
  family "MGF1" (fun H => fun | [.bytes seed, n] => do vector (MGF1 H seed (← nat? n)) | _ => none) ++
  family "OAEP-DECRYPT" (fun H => fun
    | .bytes C :: .bytes L :: K => do bytes (RSAES_OAEP_DECRYPT H (MGF1 H) (← key? K) C L)
    | .bytes C :: K => do bytes (RSAES_OAEP_DECRYPT H (MGF1 H) (← key? K) C)
    | _ => none) ++
  family "EMSA-PSS-ENCODE" (fun H => fun
    | [.int (.ofNat sLen), .bytes M, emBits, salt] => do
      vector (EMSA_PSS_ENCODE H (MGF1 H) sLen M (← nat? emBits) (← salt? sLen salt))
    | _ => none) ++
  family "EMSA-PKCS1-ENCODE" (fun H => fun
    | [.bytes id, .bytes M, emLen] => do vector (EMSA_PKCS1_v1_5_ENCODE H (← digest? id) M (← nat? emLen))
    | _ => none) ++
  family "PKCS1-SIGN" (fun H => fun
    | .bytes id :: .bytes M :: K => do vector (RSASSA_PKCS1_V1_5_SIGN H (← digest? id) (← key? K) M)
    | _ => none) ++
  family "PKCS1-VERIFY" (fun H => fun
    | [.bytes id, n, e, .bytes M, .bytes S] => do
      orFail (RSASSA_PKCS1_V1_5_VERIFY H (← digest? id) (← public? n e) M S) fun b => [.int b.toNat]
    | _ => none)

end Run.Rfc8017Second
