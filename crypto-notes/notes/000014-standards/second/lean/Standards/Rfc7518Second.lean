import Standards.Fips186
import Standards.Rfc5116
import Standards.Rfc7516Second
import Standards.Rfc8018.Fast
import Standards.Sp80056a

/-!
# RFC 7518, JSON Web Algorithms (May 2015), second text

The algorithms come in families of three, and an identifier is computed from its family and size. Integers are
strings of digits, keys are formats on the members of a JWK, and a key management algorithm is defined once for
both roles. The order is 2, 6, 3, 5, 4, so that a clause precedes its use.
-/
namespace Standards.Rfc7518Second
open Rfc7515Second Rfc7516Second Json
open Rfc8017 (Positive)
open Sec1 (Interval)
set_option exponentiation.threshold 2047

variable {V : Type} [Json V]

/-! ## 2 Terminology -/

/-- 2: an unsigned integer in the least number of octets, and in `n` octets. -/
def minimal : Format Bytes Nat := Format.exact ⟨fun x => digits 8 (x.log2 / 8 + 1) x, fun X => number X⟩

def unsigned (n : Nat) : Format Bytes Nat := .length n ≫ ⟨digits 8 n, fun X => number X.toList⟩

def Base64urlUInt : Format V Nat := encoded ≫ minimal

/-- 2: the three members of a family, by the words `Nk` in a key of AES. -/
inductive Size
  | first | second | third
  deriving DecidableEq

namespace Size

def all : List Size := [first, second, third]

abbrev Nk : Size → Nat
  | first => 4
  | second => 6
  | third => 8

instance (s : Size) : Fips197.Combination s.Nk (s.Nk + 6) := by cases s <;> infer_instance

abbrev octets (s : Size) : Nat := 4 * s.Nk
abbrev bits (s : Size) : Nat := 8 * s.octets

/-- 2: AES with keys of `bits` bits, and the SHA-2 function with outputs of twice that length. -/
def aes (s : Size) : Rfc8018.BlockCipher s.octets 16 where
  encrypt K X := Fips197.CIPHER X (s.Nk + 6) (Fips197.KEYEXPANSION s.Nk K)
  decrypt K X := Fips197.INVCIPHER X (s.Nk + 6) (Fips197.KEYEXPANSION s.Nk K)

def sha : Size → Hash
  | first => Fips180.SHA256.bytes
  | second => Fips180.SHA384.bytes
  | third => Fips180.SHA512.bytes

theorem sha_sizes (s : Size) : s.sha.L = 2 * s.octets ∧ s.sha.B ≤ 128 ∧ 2 ^ 61 ≤ s.sha.max := by
  cases s <;> decide

end Size

/-! ## 6 Cryptographic algorithms for keys -/

/-- 6.2.1.1. -/
inductive Crv
  | P256 | P384 | P521
  deriving DecidableEq

namespace Crv
open Sp800186

def bits : Crv → Nat
  | .P256 => 256
  | .P384 => 384
  | .P521 => 521

def named : Format String Crv := .among (fun c => s!"P-{c.bits}") [.P256, .P384, .P521]

def field : Crv → Fq
  | .P256 => .prime P256.p
  | .P384 => .prime P384.p
  | .P521 => .prime P521.p

def domain : (c : Crv) → Domain c.field
  | .P256 => Sp800186.P256
  | .P384 => Sp800186.P384
  | .P521 => Sp800186.P521

variable (c : Crv)

/-- 6.2.1.2 and 6.2.1.3. -/
def octets : Nat := ceilDiv c.bits 8

def coordinate : Format V c.field := encoded ≫ unsigned c.octets ≫ ⟨Fq.val, c.field.ofNat?⟩

/-- 6.2.1. -/
abbrev Point := {Q : c.field × c.field // c.domain.OnCurve (some Q)}

def point : Format (Members V) c.Point where
  write Q := (required "x" c.coordinate).write Q.val.1 ++ (required "y" c.coordinate).write Q.val.2
  read m := do (Format.only _).read (← (required "x" c.coordinate).read m, ← (required "y" c.coordinate).read m)

/-- 6.2.2.1. -/
abbrev Scalar := Interval c.domain.n

def scalar : Format V c.Scalar := encoded ≫ unsigned (ceilDiv (Sec1.clog2 c.domain.n) 8) ≫ .only _

end Crv

/-- 6.2: a public key, with `d` a private key. -/
structure EC where
  crv : Crv
  Q : crv.Point
  d : Option crv.Scalar

def EC.members : Format (Members V) EC where
  write K := (required "crv" (string ≫ Crv.named)).write K.crv ++ K.crv.point.write K.Q ++
    (optional "d" K.crv.scalar).write K.d
  read m := do
    let crv ← (required "crv" (string ≫ Crv.named)).read m
    return ⟨crv, ← crv.point.read m, ← (optional "d" crv.scalar).read m⟩

/-- 6.3. -/
def positive : Format V Positive := Base64urlUInt ≫ .only _

/-- 6.3.1. -/
abbrev RSA.Public := {P : Rfc8017.PublicKey // 3 ≤ P.e.val ∧ P.e.val ≤ P.n - 1}

def RSA.Public.members : Format (Members V) RSA.Public where
  write P := (required "n" positive).write P.val.n ++ (required "e" positive).write P.val.e
  read m := do (Format.only _).read ⟨← (required "n" positive).read m, ← (required "e" positive).read m⟩

/-- 6.3.2.7. -/
def triplet : Format (Members V) Rfc8017.Triplet where
  write T := (required "r" positive).write T.r ++ (required "d" positive).write T.d ++ (required "t" positive).write T.t
  read m := do return ⟨← (required "r" positive).read m, ← (required "d" positive).read m, ← (required "t" positive).read m⟩

def oth : Format (Members V) (List Rfc8017.Triplet) :=
  unlessEmpty "oth" (array ≫ (record ≫ triplet).each) [] (·.isEmpty)

/-- 6.3.2: the other private key parameters, all present or all absent. -/
def factors : Format (Members V) (Option Rfc8017.SecondForm) where
  write K := K.toList.flatMap fun K =>
    [("p", K.p), ("q", K.q), ("dp", K.dP), ("dq", K.dQ), ("qi", K.qInv)].map (Prod.map id positive.write) ++
      oth.write K.triplets
  read m := do
    match ← ["p", "q", "dp", "dq", "qi"].mapM fun name => (optional name positive).read m, ← oth.read m with
    | [some p, some q, some dp, some dq, some qi], triplets => return some ⟨p, q, dp, dq, qi, triplets⟩
    | [none, none, none, none, none], [] => return none
    | _, _ => none

structure RSA where
  P : RSA.Public
  «private» : Option (Positive × Option Rfc8017.SecondForm)

def RSA.members : Format (Members V) RSA where
  write K := Public.members.write K.P ++ K.private.toList.flatMap fun (d, other) =>
    (required "d" positive).write d ++ factors.write other
  read m := do
    let P ← Public.members.read m
    match ← (optional "d" positive).read m, ← factors.read m with
    | some d, other => return ⟨P, some (d, other)⟩
    | none, none => return ⟨P, none⟩
    | none, some _ => none

/-- 6.1. -/
inductive Key
  | EC (K : EC)
  | RSA (K : RSA)
  | oct (k : Bytes)

def kty : Format (Members V) String := required "kty" string

def Key.members : Format (Members V) Key where
  write
    | EC K => kty.write "EC" ++ EC.members.write K
    | RSA K => kty.write "RSA" ++ RSA.members.write K
    | oct k => kty.write "oct" ++ (required "k" encoded).write k
  read m := do
    match ← kty.read m with
    | "EC" => EC <$> EC.members.read m
    | "RSA" => RSA <$> RSA.members.read m
    | "oct" => oct <$> (required "k" encoded).read m
    | _ => none

/-- 6.1: the key in the form that an algorithm needs. An RSA key has 2048 bits or more (3.3, 3.5, 4.2, 4.3). -/
def Key.secret : Key → Result Bytes
  | oct k => pure k
  | _ => throw .noKey

def Key.rsaPublic : Key → Result Rfc8017.PublicKey
  | RSA K => do ensure .noKey (2 ^ 2047 ≤ K.P.val.n.val); return K.P
  | _ => throw .noKey

def Key.rsaPrivate : Key → Result Rfc8017.PrivateKey
  | RSA K => do return .first (← (RSA K).rsaPublic).n (← require .noKey K.private).1
  | _ => throw .noKey

def Key.point (c : Crv) : Key → Result c.Point
  | EC K => if h : K.crv = c then pure (h ▸ K.Q) else throw .noKey
  | _ => throw .noKey

def Key.scalar (c : Crv) : Key → Result c.Scalar
  | EC K => if h : K.crv = c then require .noKey (h ▸ K.d) else throw .noKey
  | _ => throw .noKey

/-- 6: the random values that one operation may draw. -/
structure Coins where
  octets : (n : Nat) → RBG n
  nonzero : (n : Nat) → {X : RBG n // ∀ x ∈ X, 0x00 ∉ x}
  scalars : (c : Crv) → Nat → c.Scalar

/-! ## 3 Cryptographic algorithms for digital signatures and MACs -/

/-- 3.1. -/
inductive Signature
  | HS (s : Size) | RS (s : Size) | ES (s : Size) | PS (s : Size) | none
  deriving DecidableEq

def Signature.all : List Signature := [HS, RS, ES, PS].flatMap Size.all.map ++ [none]

def Signature.named : Format String Signature := .among (all := all) fun
  | HS s => s!"HS{2 * s.bits}"
  | RS s => s!"RS{2 * s.bits}"
  | ES s => s!"ES{2 * s.bits}"
  | PS s => s!"PS{2 * s.bits}"
  | none => "none"

/-- 3.2: HMAC on strings of any length. -/
def MAC (H : Hash) (K text : Bytes) : Result (Vector Byte H.L) :=
  if h : K.length < H.max ∧ H.B + text.length < H.max then pure (Rfc2104.HMAC H K text) else throw .tooLong

def HS.sign (s : Size) (K input : Bytes) : Result Bytes := do
  ensure .noKey (s.sha.L ≤ K.length)
  MAC s.sha K input

/-- 3.3. -/
def Size.digestAlgorithm : Size → X690.OID
  | first => Rfc8017.id_sha256
  | second => Rfc8017.id_sha384
  | third => Rfc8017.id_sha512

/-- 3.4. -/
def Size.crv : Size → Crv
  | first => .P256
  | second => .P384
  | third => .P521

def Size.shaBits : Size → Fips186.HashFunction
  | first => Fips186.SHA256
  | second => Fips186.SHA384
  | third => Fips186.SHA512

/-- 3.4: `R || S` is the number `256^n R + S` in `2 n` octets. -/
def pair (n : Nat) : Format Bytes (Nat × Nat) :=
  unsigned (2 * n) ≫ ⟨fun (R, S) => 256 ^ n * R + S, fun N => (N / 256 ^ n, N % 256 ^ n)⟩

def ES.sign (s : Size) (d : s.crv.Scalar) (k : Nat → s.crv.Scalar) (input : Bytes) : Signing Bytes := do
  let M := bitsOfBytesMsb input
  if h : M.length < 2 ^ s.shaBits.B then
    -- 1.
    let RS ← require .invalid (← ExceptT.lift (Fips186.ECDSA.sign s.crv.domain s.shaBits M d k h))
    -- 2., 3., 4.
    return (pair s.crv.octets).write RS
  else throw .tooLong

def ES.validate (s : Size) (Q : s.crv.Point) (input signature : Bytes) : Result Unit := do
  let M := bitsOfBytesMsb input
  -- 1., 2.
  let (R, S) ← require .invalid ((pair s.crv.octets).read signature)
  -- 3.
  if h : M.length < 2 ^ s.shaBits.B then
    ensure .invalid (Fips186.ECDSA.verify s.crv.domain s.shaBits M R S Q.val h)
  else throw .tooLong

/-- 3.5. -/
theorem Size.salt (s : Size) : 8 + s.sha.L + s.sha.L < s.sha.max := by cases s <;> decide

/-- 3: the JWS Signature, and its validation. -/
def Signature.sign (coins : Coins) (key : Result Key) (input : Bytes) : Signature → Signing Bytes
  | HS s => do HS.sign s (← (← key).secret) input
  | RS s => do
    require .tooLong (Rfc8017.RSASSA_PKCS1_V1_5_SIGN s.sha s.digestAlgorithm (← (← key).rsaPrivate) input)
  | ES s => do ES.sign s (← (← key).scalar s.crv) (coins.scalars s.crv) input
  | PS s => do
    let K ← (← key).rsaPrivate
    let salt ← require .noRandomness (coins.octets s.sha.L)
    require .tooLong (Rfc8017.RSASSA_PSS_SIGN s.sha (Rfc8017.MGF1 s.sha) s.sha.L K input salt s.salt)
  | none => pure []

def Signature.validate (key : Result Key) (input signature : Bytes) : Signature → Result Unit
  | HS s => do ensure .invalid ((← HS.sign s (← (← key).secret) input) = signature)
  | RS s => do
    let P ← (← key).rsaPublic
    ensure .invalid (Rfc8017.RSASSA_PKCS1_V1_5_VERIFY s.sha s.digestAlgorithm P input signature = some true)
  | ES s => do ES.validate s (← (← key).point s.crv) input signature
  | PS s => do
    let P ← (← key).rsaPublic
    ensure .invalid (Rfc8017.RSASSA_PSS_VERIFY s.sha (Rfc8017.MGF1 s.sha) s.sha.L P input signature s.salt)
  | none => ensure .invalid (signature = [])

/-- 3.1: the algorithm that a value names. -/
def supported {α : Type} (named : Format String α) (value : Ascii) : Result α :=
  require .notUnderstood (named.read (ascii.write value))

def signer (coins : Coins) (key : Result Key) : Signer V := fun alg _ input => do
  (← supported Signature.named alg).sign coins key input

/-- 3.6: `key` selects the key, and `acceptable` is the application's choice for this object. -/
def validator (key : Object V → Result Key) (acceptable : Signature → Bool := (· ≠ .none)) : Validator V :=
  fun alg h input signature => do
    let a ← supported Signature.named alg
    ensure .notUnderstood (acceptable a)
    a.validate (key h) input signature

/-! ## 5 Cryptographic algorithms for content encryption -/

/-- 5.2.1: PKCS #7 padding for blocks of 16 octets. The last octet is the length of the padding. -/
def pkcs7 : Format Bytes Bytes := Format.exact {
  write P := P ++ .replicate (16 - P.length % 16) (.ofNatLT (16 - P.length % 16) (by omega))
  read X := X.getLast?.map fun k => X.take (X.length - k.toNat)}

def CBC_PKCS7_ENC {n : Nat} (cipher : Rfc8018.BlockCipher n 16) (X : Vector Byte n) (IV : Vector Byte 16) (P : Bytes) :
    Bytes :=
  cipher.encryptCBC X IV (pkcs7.write P) (by simp [pkcs7, Format.exact]; omega)

def CBC_PKCS7_DEC {n : Nat} (cipher : Rfc8018.BlockCipher n 16) (X : Vector Byte n) (IV : Vector Byte 16) (E : Bytes) :
    Option Bytes :=
  if h : 0 < E.length ∧ E.length % 16 = 0 then pkcs7.read (cipher.decryptCBC X IV E) else none

/-- 5.2.2. -/
structure AES_CBC_HMAC_SHA2 where
  (MAC_KEY_LEN ENC_KEY_LEN T_LEN : Nat)
  cipher : Rfc8018.BlockCipher ENC_KEY_LEN 16
  hash : Hash
  truncates : T_LEN ≤ hash.L

namespace AES_CBC_HMAC_SHA2
variable (X : AES_CBC_HMAC_SHA2) (K : Vector Byte (X.MAC_KEY_LEN + X.ENC_KEY_LEN)) (IV : Vector Byte 16) (A : Bytes)

/-- 5.2.2.1. -/
def MAC_KEY : Vector Byte X.MAC_KEY_LEN :=
  -- 1.
  .ofFn fun i => K[i.val]

def ENC_KEY : Vector Byte X.ENC_KEY_LEN := .ofFn fun i => K[X.MAC_KEY_LEN + i.val]

def AL : Result (Vector Byte 8) := do
  -- 4.
  ensure .tooLong (8 * A.length < 2 ^ 64)
  return digits 8 8 (8 * A.length)

def M (E : Bytes) : Result (Vector Byte X.hash.L) := do MAC X.hash (X.MAC_KEY K) (A ++ IV ++ E ++ (← AL A))

def T (E : Bytes) : Result (Vector Byte X.T_LEN) := do
  -- 5.
  let M ← X.M K IV A E
  have := X.truncates
  return first X.T_LEN M

def encrypt (P : Bytes) : Result (Bytes × Bytes) := do
  -- 2., 3.
  let E := CBC_PKCS7_ENC X.cipher (X.ENC_KEY K) IV P
  -- 6.
  return (E, ← X.T K IV A E)

/-- 5.2.2.2. -/
def decrypt (E T : Bytes) : Result Bytes := do
  -- 1., 2.
  ensure .invalid ((← X.T K IV A E).toList = T)
  -- 3., 4.
  require .invalid (CBC_PKCS7_DEC X.cipher (X.ENC_KEY K) IV E)

/-- 5.2.6. -/
def content : ContentEncryption := ⟨X.MAC_KEY_LEN + X.ENC_KEY_LEN, 16, X.encrypt, X.decrypt⟩

end AES_CBC_HMAC_SHA2

/-- 5.2.3, 5.2.4 and 5.2.5. -/
def Size.cbc (s : Size) : AES_CBC_HMAC_SHA2 :=
  ⟨s.octets, s.octets, s.octets, s.aes, s.sha, by have := s.sha_sizes; omega⟩

/-- 5.3, through the interface of RFC 5116, whose output is the ciphertext followed by the tag. -/
def GCM.encrypt (s : Size) (K : Vector Byte s.octets) (IV : Vector Byte 12) (A P : Bytes) : Result (Bytes × Bytes) :=
  if h : P.length ≤ 2 ^ 36 - 32 ∧ A.length ≤ 2 ^ 61 - 1 then
    pure ((Rfc5116.encryptGCM (s.aes.encrypt K) IV P A).toList.splitAt P.length)
  else throw .tooLong

def GCM.decrypt (s : Size) (K : Vector Byte s.octets) (IV : Vector Byte 12) (A C T : Bytes) : Result Bytes := do
  ensure .invalid (T.length = 16)
  require .invalid (Rfc5116.decryptGCM (s.aes.encrypt K) IV A (C ++ T))

def Size.gcm (s : Size) : ContentEncryption := ⟨s.octets, 12, GCM.encrypt s, GCM.decrypt s⟩

/-- 5.1. -/
inductive Encryption
  | CBC (s : Size) | GCM (s : Size)
  deriving DecidableEq

def Encryption.all : List Encryption := [CBC, GCM].flatMap Size.all.map

def Encryption.named : Format String Encryption := .among (all := all) fun
  | CBC s => s!"A{s.bits}CBC-HS{2 * s.bits}"
  | GCM s => s!"A{s.bits}GCM"

def Encryption.content : Encryption → ContentEncryption
  | CBC s => s.cbc.content
  | GCM s => s.gcm

/-- 7.3.2: the algorithms of 5.1, and DEFLATE, which is a parameter. -/
def algorithms (deflate : Format Bytes Bytes) : Algorithms where
  enc value := Encryption.content <$> (supported Encryption.named value).toOption
  zip value := if value = "DEF" then some deflate else none

/-! ## 4 Cryptographic algorithms for key management -/

/-- 4. -/
inductive Role
  | producer (coins : Coins)
  | recipient

/-- 4: a producer's header records the random value that it draws. -/
def Role.drawn (X : Bytes) : Role → Result Unit
  | producer coins => do ensure .malformed ((← require .noRandomness (coins.octets X.length)).toList = X)
  | recipient => pure ()

/-- 4: a Header Parameter that must be present, and one that may be absent. -/
def parameter {α : Type} (f : Format (Members V) α) (h : Object V) : Result α := require .notUnderstood (f.read h.val)

/-- 4.2. -/
def RSA1_5 (key : Key) : Role → Result Cipher
  | .producer coins => do
    let P ← key.rsaPublic
    return fun CEK => do
      let ⟨PS, nonzero⟩ := coins.nonzero (Rfc8017.k P.n - CEK.length - 3)
      discard (require .noRandomness PS)
      require .tooLong (Rfc8017.RSAES_PKCS1_V1_5_ENCRYPT P CEK PS nonzero)
  | .recipient => do
    let K ← key.rsaPrivate
    return fun C => require .invalid (Rfc8017.RSAES_PKCS1_V1_5_DECRYPT K C)

/-- 4.3. -/
def OAEP (H : Hash) (key : Key) : Role → Result Cipher
  | .producer coins => do
    let P ← key.rsaPublic
    return fun CEK => do
      let seed ← require .noRandomness (coins.octets H.L)
      require .tooLong (Rfc8017.RSAES_OAEP_ENCRYPT H (Rfc8017.MGF1 H) P CEK [] seed)
  | .recipient => do
    let K ← key.rsaPrivate
    return fun C => require .invalid (Rfc8017.RSAES_OAEP_DECRYPT H (Rfc8017.MGF1 H) K C)

/-- 4.4: octets as blocks of 64 bits. -/
def semiblocks (n : Nat) : Format Bytes (Vector Rfc3394.Block64 n) where
  write B := B.toList.flatMap fun b => bytesOfBitsMsb (n := 8) b
  read X := if h : X.length = 8 * n then some (.ofFn fun i => first 64 (bitsOfBytesMsb (block 8 X ⟨i, by omega⟩))) else none

def KW (s : Size) (role : Role) (kek : Bytes) : Cipher := fun X => do
  let K ← sized .noKey s.octets kek
  match role with
  | .producer _ =>
    let n := X.length / 8
    if h : 2 ≤ n ∧ 6 * n < 2 ^ 64 then
      let P ← require .invalid ((semiblocks n).read X)
      return (semiblocks (n + 1)).write (Rfc3394.Indexed.wrap K Rfc3394.defaultIV P)
    else throw .invalid
  | .recipient =>
    let n := X.length / 8 - 1
    if h : 2 ≤ n ∧ 6 * n < 2 ^ 64 then
      let C ← require .invalid ((semiblocks (n + 1)).read X)
      (semiblocks n).write <$> require .invalid (Rfc3394.Indexed.unwrap K Rfc3394.defaultIV C)
    else throw .invalid

/-- 4.6.1.1: the members of "epk". -/
def epk : Format (Members V) (Members V) := required "epk" record

/-- 4.6.2: `Z` for a key on one of the curves of 6.2.1.1. -/
def ECDH (key : Key) (h : Object V) (role : Role) : Result Bytes := do
  let .EC ⟨c, Qe, none⟩ ← parameter (epk ≫ Key.members) h | throw .notUnderstood
  let (d, Q) ← match role with
    | .producer coins => do
      let de := coins.scalars c 0
      ensure .malformed (c.domain.mul de c.domain.G = Qe.val)
      pure (de, ← key.point c)
    | .recipient => do pure (← key.scalar c, Qe)
  require .invalid (Sp80056a.ECC.CDH c.domain d Q)

/-- 4.6.2: `Datalen || Data`. -/
def counted (Data : Bytes) : Result Bytes := do
  ensure .tooLong (Data.length < 2 ^ 32)
  return digits 8 4 Data.length ++ Data

def OtherInfo (AlgorithmID : Ascii) (apu apv : Option Bytes) (keydatalen : Nat) : Result Bytes := do
  ensure .malformed (∀ u ∈ apu, ∀ v ∈ apv, u ≠ v)
  ensure .tooLong (keydatalen < 2 ^ 32)
  return (← counted (ASCII AlgorithmID)) ++ (← counted (apu.elim [] id)) ++ (← counted (apv.elim [] id)) ++
    digits 8 4 keydatalen

/-- 4.6.2: octet `a` of the key is octet `a mod 32` of the hash value in round `⌊a / 32⌋ + 1`. -/
def concatKDF (Z OtherInfo : Bytes) (n : Nat) : Result (Vector Byte n) :=
  if h : 4 + Z.length + OtherInfo.length < 2 ^ 61 ∧ 0 < n ∧ n ≤ 32 * (2 ^ 32 - 1) then
    pure (.ofFn fun a =>
      (Fips180.SHA256.bytes (digits 8 4 (a / 32 + 1) ++ Z ++ OtherInfo) (by bound))[a.val % 32]'(Nat.mod_lt _ (by decide)))
  else throw .tooLong

/-- 4.6: the agreed key of `n` octets, where the parameter `name` gives AlgorithmID. -/
def agreed (Z : Result Bytes) (h : Object V) (name : String) (n : Nat) : Result Bytes := do
  let info ← OtherInfo (← algorithm h name) (← parameter (optional "apu" encoded) h)
    (← parameter (optional "apv" encoded) h) (8 * n)
  concatKDF (← Z) info n

def ECDH_ES (Z : Result Bytes) (h : Object V) (keyLength : Nat) (role : Role) : (wrapping : Option Size) → KeyManagement
  | none => .directKeyAgreement (agreed Z h "enc" keyLength)
  | some s => .keyAgreementWithKeyWrapping (agreed Z h "alg" s.octets) (KW s role)

/-- 4.7. -/
def GCMKW (s : Size) (key : Key) (h : Object V) (role : Role) : Result Cipher := do
  let K ← sized .noKey s.octets (← key.secret)
  let iv ← parameter (required "iv" (encoded ≫ .length 12)) h
  let tag ← parameter (required "tag" (encoded ≫ .length 16)) h
  role.drawn iv
  match role with
  | .producer _ => return fun CEK => do
      let (C, T) ← GCM.encrypt s K iv [] CEK
      ensure .malformed (T = tag)
      return C
  | .recipient => return fun C => GCM.decrypt s K iv [] C tag

/-- 4.8.1.1. -/
def p2s : Format (Members V) {X : Bytes // 8 ≤ X.length} := required "p2s" (encoded ≫ .only _)

def salt (Alg : String) (SaltInput : Bytes) : Bytes := UTF8 Alg ++ 0x00 :: SaltInput

/-- 4.8.1.2. -/
def p2c : Format (Members V) Positive := required "p2c" (integer ≫ {
  write c := c.val
  read c := if h : 0 < c then some ⟨c.toNat, by omega⟩ else none})

/-- 4.8: the password is the value of a symmetric key. -/
def PBES2 (s : Size) (Alg : String) (key : Key) (h : Object V) (role : Role) : Result Cipher := do
  let P ← key.secret
  let SaltInput ← parameter p2s h
  let c ← parameter p2c h
  role.drawn SaltInput
  let kek ← require .tooLong
    (Rfc8018.PBKDF2 (Rfc8018.HMAC.PRF s.sha) P (salt Alg SaltInput) c ⟨s.octets, by cases s <;> decide⟩)
  return KW s role kek

/-- 4.1. -/
inductive Management
  | RSA1_5 | RSA_OAEP | RSA_OAEP_256 | KW (s : Size) | dir | ECDH_ES (wrapping : Option Size) | GCMKW (s : Size)
  | PBES2 (s : Size)
  deriving DecidableEq

def Management.all : List Management :=
  [RSA1_5, RSA_OAEP, RSA_OAEP_256, dir, ECDH_ES none] ++ [KW, ECDH_ES ∘ some, GCMKW, PBES2].flatMap Size.all.map

def Management.named : Format String Management := .among (all := all) fun
  | RSA1_5 => "RSA1_5"
  | RSA_OAEP => "RSA-OAEP"
  | RSA_OAEP_256 => "RSA-OAEP-256"
  | KW s => s!"A{s.bits}KW"
  | dir => "dir"
  | ECDH_ES none => "ECDH-ES"
  | ECDH_ES (some s) => s!"ECDH-ES+A{s.bits}KW"
  | GCMKW s => s!"A{s.bits}GCMKW"
  | PBES2 s => s!"PBES2-HS{2 * s.bits}+A{s.bits}KW"

def Management.parameters : Management → List String
  | ECDH_ES _ => ["epk", "apu", "apv"]
  | GCMKW _ => ["iv", "tag"]
  | PBES2 _ => ["p2s", "p2c"]
  | _ => []

def Management.mode (role : Role) (key : Key) (h : Object V) (keyLength : Nat) : Management → Result KeyManagement
  | RSA1_5 => .keyEncryption <$> Rfc7518Second.RSA1_5 key role
  | RSA_OAEP => .keyEncryption <$> OAEP Fips180.SHA1.bytes key role
  | RSA_OAEP_256 => .keyEncryption <$> OAEP Fips180.SHA256.bytes key role
  | KW s => do
    let K ← sized .noKey s.octets (← key.secret)
    return .keyWrapping (Rfc7518Second.KW s role K)
  | dir => .directEncryption <$> key.secret
  | ECDH_ES wrapping => pure (Rfc7518Second.ECDH_ES (ECDH key h role) h keyLength role wrapping)
  | GCMKW s => .keyWrapping <$> Rfc7518Second.GCMKW s key h role
  | PBES2 s => .keyWrapping <$> Rfc7518Second.PBES2 s (named.write (PBES2 s)) key h role

/-- 4.1: `key` selects the key, and `acceptable` is the application's choice of algorithms. -/
def keying (role : Role) (key : Object V → Result Key) (acceptable : Management → Bool := fun _ => true) : Keying V :=
  fun alg h keyLength => do
    let a ← supported Management.named alg
    ensure .notUnderstood (acceptable a)
    a.mode role (← key h) h keyLength

/-! ## 7 Implementation requirements -/

/-- 7.1.1. -/
inductive Requirement
  | Required | «Recommended+» | Recommended | «Recommended-» | Optional
  deriving DecidableEq

/-- 7.1.2. -/
def Signature.requirement : Signature → Requirement
  | HS .first => .Required
  | RS .first => .Recommended
  | ES .first => .«Recommended+»
  | _ => .Optional

def Management.requirement : Management → Requirement
  | RSA1_5 => .«Recommended-»
  | RSA_OAEP | ECDH_ES none => .«Recommended+»
  | dir | KW .first | KW .third | ECDH_ES (some .first) | ECDH_ES (some .third) => .Recommended
  | _ => .Optional

def Encryption.requirement : Encryption → Requirement
  | CBC .second | GCM .second => .Optional
  | CBC _ => .Required
  | GCM _ => .Recommended

/-- 7.4.2. -/
def Key.requirement : Key → Requirement
  | EC _ => .«Recommended+»
  | _ => .Required

/-- 7.6.2. -/
def Crv.requirement : Crv → Requirement
  | P256 => .«Recommended+»
  | _ => .Optional

/-! ## A Algorithm identifier cross-reference -/

/-- A: the place of a size in its family, from 0. -/
def Size.index (s : Size) : Nat := s.Nk / 2 - 2

/-- A.1. -/
def Signature.oid : Signature → Option X690.OID
  | HS s => some [1, 2, 840, 113549, 2, 9 + s.index]
  | RS s => some [1, 2, 840, 113549, 1, 1, 11 + s.index]
  | ES s => some [1, 2, 840, 10045, 4, 3, 2 + s.index]
  | PS _ => some [1, 2, 840, 113549, 1, 1, 10]
  | none => Option.none

/-- A.2. -/
def Management.oid : Management → Option X690.OID
  | RSA1_5 => some [1, 2, 840, 113549, 1, 1, 1]
  | RSA_OAEP | RSA_OAEP_256 => some [1, 2, 840, 113549, 1, 1, 7]
  | ECDH_ES none => some [1, 3, 132, 1, 12]
  | KW s => some [2, 16, 840, 1, 101, 3, 4, 1, 5 + 20 * s.index]
  | _ => none

/-- A.3. -/
def Encryption.oid : Encryption → X690.OID
  | CBC s => [2, 16, 840, 1, 101, 3, 4, 1, 2 + 20 * s.index]
  | GCM s => [2, 16, 840, 1, 101, 3, 4, 1, 6 + 20 * s.index]

end Standards.Rfc7518Second
