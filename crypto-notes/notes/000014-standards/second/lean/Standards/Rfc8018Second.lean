import Standards.X690
import Standards.Fips180.Fast
import Standards.Fips197.Fast
import Standards.Rfc2104

/-!
# RFC 8018, PKCS #5: Password-Based Cryptography Specification Version 2.1 (January 2017), second text

The text follows the two layers of Section 3. A scheme is defined for any type of key, and a password-based
scheme is a conventional one composed with a key derivation. Iteration is the orbit of a function, a derived key
is given octet by octet, and an ASN.1 type is the partial function that reads its values.
`Theorems/Rfc8018Second` states the same with sums over GF(2), relations and the steps of the text.
-/
namespace Standards.Rfc8018Second
open X690 (Value OID)

variable {α Key : Type} {n k : Nat}

/-! ## 2 Notation -/

/-- 2. -/
abbrev Positive := {n : Nat // 0 < n}

instance (n : Positive) : NeZero n.val := ⟨Nat.ne_of_gt n.2⟩

/-- 2: `X<i..j>`. -/
def substring (X : Bytes) (i j : Nat) (h : i ≤ j ∧ j < X.length := by bound) : Vector Byte (j + 1 - i) :=
  .ofFn fun a => X[i + a.val]

/-- 2: the outputs that stop an operation. `undefined` is for an input on which the underlying hash function
has no value. -/
inductive Error
  | derivedKeyTooLong
  | decryptionError
  | undefined
  deriving DecidableEq

abbrev Result := Except Error

/-! ## 4 Salt and iteration count -/

/-- 4.2: `x, f(x), …, fⁿ(x)`. -/
def orbit (f : α → α) (x : α) (n : Nat) : Vector α (n + 1) :=
  ⟨((List.replicate n ()).scanl (fun y _ => f y) x).toArray, by simp⟩

/-! ## 5 Key derivation functions -/

/-- 5. -/
abbrev KDF := (P S : Bytes) → (c dkLen : Positive) → Result (Vector Byte dkLen)

/-- 5.1: a hash function as a map from its messages to its messages. -/
def rehash (Hash : Hash) (T : {T : Bytes // T.length < Hash.max}) : {T : Bytes // T.length < Hash.max} :=
  ⟨Hash T.1 T.2, by have := Hash.sizes; bound⟩

theorem length_repeat_rehash (Hash : Hash) (c : Positive) (T) : (Nat.repeat (rehash Hash) c T).1.length = Hash.L := by
  obtain ⟨_ | c, h⟩ := c
  · omega
  · simp [Nat.repeat, rehash]

def PBKDF1 (Hash : Hash) : KDF := fun P S c dkLen =>
  -- 1.
  if h1 : dkLen > Hash.L then throw .derivedKeyTooLong
  else if h2 : (P ++ S).length < Hash.max then
    -- 2., 3.
    have := dkLen.2
    let T_c := Nat.repeat (rehash Hash) c ⟨P ++ S, h2⟩
    have : T_c.1.length = Hash.L := length_repeat_rehash ..
    pure ((substring T_c 0 (dkLen - 1)).cast (by omega))
  else throw .undefined

/-- 5.2: the option `PRF`. `key P` is `PRF (P, ·)` on strings of fewer than `max` octets, if `P` is a key. -/
structure PRF where
  hLen : Positive
  max : Nat
  key : Bytes → Option ({X : Bytes // X.length < max} → Vector Byte hLen)
  closed : hLen < max

/-- 5.2: `INT (i)`, the digits of `i` in base 256. -/
def INT (i : Fin (2 ^ 32)) : Vector Byte 4 := .ofFn fun a => .ofNat 8 (i.val / 256 ^ a.rev.val)

/-- 5.2: `U_1 \xor U_2 \xor … \xor U_c`, where `g` is `PRF (P, ·)` and `X` is `S || INT (i)`. -/
def PRF.sum (PRF : PRF) (g : {X : Bytes // X.length < PRF.max} → Vector Byte PRF.hLen)
    (X : {X : Bytes // X.length < PRF.max}) (c : Positive) : Vector Byte PRF.hLen :=
  let U := orbit (fun U => g ⟨U, by have := PRF.closed; bound⟩) (g X) (c - 1)
  U.foldl (· ^^^ ·) (.replicate _ 0)

/-- 5.2: octet `a` of the key is octet `a mod hLen` of `T_(⌊a / hLen⌋ + 1)`. -/
def PBKDF2 (PRF : PRF) : KDF := fun P S c dkLen =>
  -- 1.
  if h1 : dkLen.val > (2 ^ 32 - 1) * PRF.hLen then throw .derivedKeyTooLong
  else match PRF.key P, Nat.decLt (S.length + 4) PRF.max with
    | some g, isTrue h =>
      -- 2.
      let l := ceilDiv dkLen PRF.hLen
      have : l ≤ 2 ^ 32 - 1 := ceilDiv_le (by omega)
      -- 3.
      let T : Vector (Vector Byte PRF.hLen) l :=
        .ofFn fun i => PRF.sum g ⟨S ++ INT ⟨i.val + 1, by omega⟩, by bound⟩ c
      -- 4., 5.
      pure (.ofFn fun a =>
        have := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ Nat.lt_of_lt_of_le a.isLt (le_ceilDiv_mul dkLen PRF.hLen))
        have := Nat.mod_lt a PRF.hLen.2
        T[a.val / PRF.hLen][a.val % PRF.hLen])
    | _, _ => throw .undefined

/-- 4.1: the salt of the note, `S = KDF (P, M)`. -/
def derivedSalt (KDF : KDF) (P M : Bytes) (c length : Positive) : Result (Vector Byte length) := KDF P M c length

/-! ## 6 Encryption schemes -/

/-- 6. Parameters such as an initialization vector are part of the scheme. -/
structure EncryptionScheme (Key : Type) where
  encrypt : Key → (M : Bytes) → Result Bytes
  decrypt : Key → (C : Bytes) → Result Bytes

/-- 3: the scheme whose key is a password, from which `derive` gives the key of `E`. -/
def EncryptionScheme.under (E : EncryptionScheme Key) (derive : Bytes → Result Key) : EncryptionScheme Bytes where
  encrypt P M := do E.encrypt (← derive P) M
  decrypt P C := do E.decrypt (← derive P) C

/-- 6.1: the underlying block cipher, on blocks of `k` octets. -/
structure BlockCipher (Key : Type) (k : Nat) where
  forward : Key → Vector Byte k → Vector Byte k
  inverse : Key → Vector Byte k → Vector Byte k

/-- 6.1: `psLen` octets, each with the value `psLen`. -/
def PS (psLen : Nat) (h : psLen < 256 := by bound) : Bytes := .replicate psLen (.ofNatLT psLen h)

/-- 6.1: the encoded message, for blocks of `k` octets. -/
def pad (k : Nat) (M : Bytes) (_h : 0 < k ∧ k < 256 := by bound) : Bytes := M ++ PS (k - M.length % k)

/-- 6.1: the message before a padding string of 1 to `k` octets, if `EM` ends with one. -/
def separate (k : Nat) (EM : Bytes) (_h : 0 < k ∧ k < 256 := by bound) : Option Bytes :=
  (between 1 k).findSome? fun ⟨psLen, _⟩ =>
    if PS psLen <:+ EM then some (EM.take (EM.length - psLen)) else none

/-- 6.1: a string as blocks. -/
def blocks (k : Nat) (X : Bytes) : List (Vector Byte k) := (List.finRange (X.length / k)).map (block k X)

/-- 6.1: CBC mode with padding. The blocks satisfy `C_0 = IV` and `C_j = E (EM_j \xor C_(j-1))`. -/
def CBC_Pad (cipher : BlockCipher Key k) (IV : Vector Byte k) (h : 0 < k ∧ k < 256 := by bound) :
    EncryptionScheme Key where
  encrypt K M :=
    let C := (blocks k (pad k M)).scanl (fun C EM => cipher.forward K (EM ^^^ C)) IV
    pure (C.tail.flatMap (·.toList))
  decrypt K C :=
    if k ∣ C.length then
      let EM := List.zipWith (fun C C' => cipher.inverse K C ^^^ C') (blocks k C) (IV :: blocks k C)
      (separate k (EM.flatMap (·.toList))).elim (throw .decryptionError) pure
    else throw .decryptionError

/-- 6.1: the conventional scheme in PBES1, whose key `DK` is `K || IV`. -/
def PBES1.inner (cipher : BlockCipher (Vector Byte 8) 8) : EncryptionScheme (Vector Byte 16) where
  encrypt DK := (CBC_Pad cipher (substring DK 8 15)).encrypt (substring DK 0 7)
  decrypt DK := (CBC_Pad cipher (substring DK 8 15)).decrypt (substring DK 0 7)

def PBES1 (Hash : Hash) (cipher : BlockCipher (Vector Byte 8) 8) (S : Vector Byte 8) (c : Positive) :
    EncryptionScheme Bytes :=
  (PBES1.inner cipher).under (PBKDF1 Hash · S c ⟨16, by decide⟩)

/-- 6.2. -/
def PBES2 (KDF : KDF) {dkLen : Positive} (E : EncryptionScheme (Vector Byte dkLen)) (S : Bytes) (c : Positive) :
    EncryptionScheme Bytes :=
  E.under (KDF · S c dkLen)

/-! ## 7 Message authentication schemes -/

/-- 7. -/
inductive Verdict
  | correct
  | incorrect
  deriving DecidableEq

structure AuthenticationScheme (Key : Type) where
  generate : Key → (M : Bytes) → Result Bytes
  verify : Key → (M T : Bytes) → Result Verdict

/-- 3: the scheme whose key is a password. -/
def AuthenticationScheme.under (A : AuthenticationScheme Key) (derive : Bytes → Result Key) :
    AuthenticationScheme Bytes where
  generate P M := do A.generate (← derive P) M
  verify P M T := do A.verify (← derive P) M T

/-- 7.1. -/
def PBMAC1 (KDF : KDF) {dkLen : Positive} (A : AuthenticationScheme (Vector Byte dkLen)) (S : Bytes)
    (c : Positive) : AuthenticationScheme Bytes :=
  A.under (KDF · S c dkLen)

/-! ## B Supporting techniques -/

/-- B.1.1 and B.1.2: the password is the key of HMAC. -/
def HMAC (H : Hash) : PRF where
  hLen := ⟨H.L, H.sizes.1⟩
  max := H.max - H.B
  key K := if h : K.length < H.max then some fun X => Rfc2104.HMAC H K X (by have := X.2; omega) else none
  closed := by have := H.sizes; bound

/-- B.2: the functions that the older schemes rest on. RC2 takes the effective key bits, RC5 the rounds. -/
structure Legacy where
  MD2 : {H : Hash // H.L = 16}
  MD5 : {H : Hash // H.L = 16}
  DES : BlockCipher (Vector Byte 8) 8
  DES_EDE3 : BlockCipher (Vector Byte 24) 8
  RC2 : {b // 1 ≤ b ∧ b ≤ 1024} → BlockCipher {K : Bytes // 1 ≤ K.length ∧ K.length ≤ 128} 8
  RC5_64 : {r // 8 ≤ r ∧ r ≤ 127} → BlockCipher {K : Bytes // K.length ≤ 256} 8
  RC5_128 : {r // 8 ≤ r ∧ r ≤ 127} → BlockCipher {K : Bytes // K.length ≤ 256} 16

/-- B.2: a cipher with keys of several lengths, on keys of `n` octets. -/
def BlockCipher.fix {p : Bytes → Prop} (cipher : BlockCipher {K // p K} k) (n : Nat) (h : ∀ K : Vector Byte n, p K) :
    BlockCipher (Vector Byte n) k where
  forward K := cipher.forward ⟨K, h K⟩
  inverse K := cipher.inverse ⟨K, h K⟩

/-- B.2.5. -/
def AES128 : BlockCipher (Vector Byte 16) 16 := ⟨fun K X => Fips197.AES_128 X K, fun K X => Fips197.INVAES_128 X K⟩
def AES192 : BlockCipher (Vector Byte 24) 16 := ⟨fun K X => Fips197.AES_192 X K, fun K X => Fips197.INVAES_192 X K⟩
def AES256 : BlockCipher (Vector Byte 32) 16 := ⟨fun K X => Fips197.AES_256 X K, fun K X => Fips197.INVAES_256 X K⟩

/-- B.3: the pseudorandom function as a message authentication scheme with keys of `n` octets. -/
def PRF.generate (PRF : PRF) (K M : Bytes) : Result Bytes :=
  match PRF.key K, Nat.decLt M.length PRF.max with
  | some g, isTrue h => pure (g ⟨M, h⟩)
  | _, _ => throw .undefined

def PRF.scheme (PRF : PRF) (n : Nat) : AuthenticationScheme (Vector Byte n) where
  generate K := PRF.generate K
  verify K M T := do return if (← PRF.generate K M) = T then .correct else .incorrect

/-! ## A and C, ASN.1 syntax -/

/-- A: a type, as the function that reads its values and no others. -/
abbrev Reader (α : Type) := Value → Option α

def NULL : Reader Unit
  | .null => some ()
  | _ => none

def INTEGER : Reader Int
  | .integer i => some i
  | _ => none

def OBJECT_IDENTIFIER : Reader OID
  | .oid components => some components
  | _ => none

def OCTET_STRING : Reader Bytes
  | .octetString x => some x
  | _ => none

/-- A: the constraints `(a..MAX)`, `(a..b)` and `(SIZE(n))`. -/
def INTEGER.positive : Reader Positive := fun v => do
  let .ofNat i ← INTEGER v | none
  if h : 0 < i then some ⟨i, h⟩ else none

def INTEGER.range (a b : Nat) : Reader {i // a ≤ i ∧ i ≤ b} := fun v => do
  let .ofNat i ← INTEGER v | none
  if h : _ then some ⟨i, h⟩ else none

def OCTET_STRING.size (n : Nat) : Reader (Vector Byte n) := fun v => do
  let x ← OCTET_STRING v
  if h : x.length = n then some (first n x) else none

def CHOICE {β : Type} (a : Reader α) (b : Reader β) : Reader (α ⊕ β) := fun v => .inl <$> a v <|> .inr <$> b v

/-- A: the components of a sequence, read from the left. -/
abbrev Components := StateT (List Value) Option

def component (type : Reader α) : Components α
  | v :: rest => (·, rest) <$> type v
  | [] => none

def OPTIONAL (type : Reader α) : Components (Option α) := optional (component type)

/-- A: the default value `d`, which means `a`, is left out of an encoding. -/
def DEFAULT (type : Reader α) (d : Value) (a : α) : Components α := do
  return (← OPTIONAL fun v => if v = d then none else type v).elim a id

def SEQUENCE (components : Components α) : Reader α
  | .sequence values => do
    let (a, []) ← components values | none
    some a
  | _ => none

/-- C: an information object `{type IDENTIFIED BY id}`. All sets of objects are open to additions. -/
structure Object where
  id : OID
  type : Value → Bool

def identified (type : Reader α) (id : OID) : Object := ⟨id, fun v => (type v).isSome⟩

structure Algorithm where
  algorithm : OID
  parameters : Option Value

def AlgorithmIdentifier (set : List Object) : Reader Algorithm := SEQUENCE do
  let algorithm ← component OBJECT_IDENTIFIER
  let parameters ← OPTIONAL fun v => if set.all fun o => o.id = algorithm → o.type v then some v else none
  return {algorithm, parameters}

/-- C: basic object identifiers. -/
def nistAlgorithms : OID := [2, 16, 840, 1, 101, 3, 4]
def oiw : OID := [1, 3, 14]
def rsadsi : OID := [1, 2, 840, 113549]
def pkcs : OID := rsadsi ++ [1]
def pkcs_5 : OID := pkcs ++ [5]
def digestAlgorithm : OID := rsadsi ++ [2]
def encryptionAlgorithm : OID := rsadsi ++ [3]
def aes : OID := nistAlgorithms ++ [1]

/-- B.1.1 and B.1.2: `id-hmacWithSHA1` to `id-hmacWithSHA512-256`, with their hash functions. -/
def hmacWith : List (OID × Hash) :=
  open Fips180 in
  [SHA1.bytes, SHA224.bytes, SHA256.bytes, SHA384.bytes, SHA512.bytes, SHA512_224.bytes, SHA512_256.bytes].mapIdx
    fun i H => (digestAlgorithm ++ [7 + i], H)

def id_hmacWithSHA1 : OID := digestAlgorithm ++ [7]

/-- B.1 and B.3: the function that an identifier names. -/
def Algorithm.prf (a : Algorithm) : Option PRF := do
  guard (a.parameters.all (NULL · |>.isSome))
  HMAC <$> hmacWith.lookup a.algorithm

/-- A.2. -/
def id_PBKDF2 : OID := pkcs_5 ++ [12]
def PBKDF2_SaltSources : List Object := []
def PBKDF2_PRFs : List Object := hmacWith.map fun (id, _) => identified NULL id

structure PBKDF2_params where
  salt : Bytes ⊕ Algorithm
  iterationCount : Positive
  keyLength : Option Positive
  prf : Algorithm

def PBKDF2_params.read : Reader PBKDF2_params := SEQUENCE do
  let salt ← component (CHOICE OCTET_STRING (AlgorithmIdentifier PBKDF2_SaltSources))
  let iterationCount ← component INTEGER.positive
  let keyLength ← OPTIONAL INTEGER.positive
  let prf ← DEFAULT (AlgorithmIdentifier PBKDF2_PRFs)
    (.sequence [.oid id_hmacWithSHA1, .null]) ⟨id_hmacWithSHA1, some .null⟩
  return {salt, iterationCount, keyLength, prf}

/-- A.2: what an identifier of a key derivation function conveys. -/
structure Derivation where
  keyLength : Option Positive
  derive : (dkLen : Positive) → (P : Bytes) → Result (Vector Byte dkLen)

def Algorithm.derivation (a : Algorithm) : Option Derivation := do
  guard (a.algorithm = id_PBKDF2)
  let {salt := .inl S, iterationCount := c, keyLength, prf} ← PBKDF2_params.read (← a.parameters) | none
  let PRF ← prf.prf
  return ⟨keyLength, fun dkLen P => PBKDF2 PRF P S c dkLen⟩

/-- A.3. -/
structure PBEParameter where
  salt : Vector Byte 8
  iterationCount : Int

def PBEParameter.read : Reader PBEParameter := SEQUENCE do
  let salt ← component (OCTET_STRING.size 8)
  let iterationCount ← component INTEGER
  return {salt, iterationCount}

/-- A.3: the table, where RC2 has 64 effective key bits (6.1.1). -/
def pbeWith (L : Legacy) : List (OID × Hash × BlockCipher (Vector Byte 8) 8) :=
  let RC2 := (L.RC2 ⟨64, by decide⟩).fix 8 (by simp)
  [(pkcs_5 ++ [1], L.MD2, L.DES), (pkcs_5 ++ [4], L.MD2, RC2),
   (pkcs_5 ++ [3], L.MD5, L.DES), (pkcs_5 ++ [6], L.MD5, RC2),
   (pkcs_5 ++ [10], Fips180.SHA1.bytes, L.DES), (pkcs_5 ++ [11], Fips180.SHA1.bytes, RC2)]

def Algorithm.pbes1 (L : Legacy) (a : Algorithm) : Option (EncryptionScheme Bytes) := do
  let (Hash, cipher) ← (pbeWith L).lookup a.algorithm
  let {salt, iterationCount} ← PBEParameter.read (← a.parameters)
  return PBES1 Hash cipher salt (← INTEGER.positive (.integer iterationCount))

/-- B.2.1 to B.2.5. -/
def desCBC : OID := [1, 3, 14, 3, 2, 7]
def des_EDE3_CBC : OID := encryptionAlgorithm ++ [7]
def rc2CBC : OID := encryptionAlgorithm ++ [2]
def rc5_CBC_PAD : OID := encryptionAlgorithm ++ [9]
def aes128_CBC_PAD : OID := aes ++ [2]
def aes192_CBC_PAD : OID := aes ++ [22]
def aes256_CBC_PAD : OID := aes ++ [42]

/-- B.2.3. -/
structure RC2_CBC_Parameter where
  rc2ParameterVersion : Option Int
  iv : Vector Byte 8

def RC2_CBC_Parameter.read : Reader RC2_CBC_Parameter := SEQUENCE do
  let rc2ParameterVersion ← OPTIONAL INTEGER
  let iv ← component (OCTET_STRING.size 8)
  return {rc2ParameterVersion, iv}

def effectiveKeyBits : (rc2ParameterVersion : Option Int) → Option {b // 1 ≤ b ∧ b ≤ 1024}
  | none => some ⟨32, by decide⟩
  | some 160 => some ⟨40, by decide⟩
  | some 120 => some ⟨64, by decide⟩
  | some 58 => some ⟨128, by decide⟩
  | some b => (INTEGER.range 256 1024 (.integer b)).map fun ⟨b, _⟩ => ⟨b, by omega⟩

/-- B.2.4. -/
structure RC5_CBC_Parameters where
  rounds : {r // 8 ≤ r ∧ r ≤ 127}
  blockSizeInBits : {b // 64 ≤ b ∧ b ≤ 64} ⊕ {b // 128 ≤ b ∧ b ≤ 128}
  iv : Option Bytes

def RC5_CBC_Parameters.read : Reader RC5_CBC_Parameters := SEQUENCE do
  let _version ← component (INTEGER.range 16 16)
  let rounds ← component (INTEGER.range 8 127)
  let blockSizeInBits ← component (CHOICE (INTEGER.range 64 64) (INTEGER.range 128 128))
  let iv ← OPTIONAL OCTET_STRING
  return {rounds, blockSizeInBits, iv}

def RC5_CBC_Parameters.IV (p : RC5_CBC_Parameters) (k : Nat) : Option (Vector Byte k) :=
  p.iv.elim (some (.replicate k 0)) fun iv => OCTET_STRING.size k (.octetString iv)

/-- C. -/
def SupportingAlgorithms : List Object := [
  identified NULL id_hmacWithSHA1,
  identified (OCTET_STRING.size 8) desCBC,
  identified (OCTET_STRING.size 8) des_EDE3_CBC,
  identified RC2_CBC_Parameter.read rc2CBC,
  identified RC5_CBC_Parameters.read rc5_CBC_PAD,
  identified (OCTET_STRING.size 16) aes128_CBC_PAD,
  identified (OCTET_STRING.size 16) aes192_CBC_PAD,
  identified (OCTET_STRING.size 16) aes256_CBC_PAD]

/-- B.2: the scheme that an identifier names, on keys of `dkLen` octets, if it has such keys. -/
def Algorithm.encryption (L : Legacy) (a : Algorithm) (dkLen : Nat) :
    Option (EncryptionScheme (Vector Byte dkLen)) := do
  let parameters ← a.parameters
  let fixed {n k : Nat} (cipher : BlockCipher (Vector Byte n) k) (h : 0 < k ∧ k < 256 := by decide) :
      Option (EncryptionScheme (Vector Byte dkLen)) := do
    if e : n = dkLen then some (e ▸ CBC_Pad cipher (← OCTET_STRING.size k parameters)) else none
  if a.algorithm = desCBC then fixed L.DES
  else if a.algorithm = des_EDE3_CBC then fixed L.DES_EDE3
  else if a.algorithm = aes128_CBC_PAD then fixed AES128
  else if a.algorithm = aes192_CBC_PAD then fixed AES192
  else if a.algorithm = aes256_CBC_PAD then fixed AES256
  else if a.algorithm = rc2CBC then
    let p ← RC2_CBC_Parameter.read parameters
    let b ← effectiveKeyBits p.rc2ParameterVersion
    if h : 1 ≤ dkLen ∧ dkLen ≤ 128 then some (CBC_Pad ((L.RC2 b).fix dkLen (by simpa)) p.iv) else none
  else if a.algorithm = rc5_CBC_PAD then
    let p ← RC5_CBC_Parameters.read parameters
    if h : dkLen ≤ 256 then
      match p.blockSizeInBits with
      | .inl _ => some (CBC_Pad ((L.RC5_64 p.rounds).fix dkLen (by simpa)) (← p.IV 8))
      | .inr _ => some (CBC_Pad ((L.RC5_128 p.rounds).fix dkLen (by simpa)) (← p.IV 16))
    else none
  else none

/-- A.4 and A.5. The two types differ in the names of a field and of two sets, which have the same objects. -/
def id_PBES2 : OID := pkcs_5 ++ [13]
def id_PBMAC1 : OID := pkcs_5 ++ [14]
def KDFs : List Object := [identified PBKDF2_params.read id_PBKDF2]

structure Params where
  keyDerivationFunc : Algorithm
  scheme : Algorithm

def Params.read (KDFs : List Object) : Reader Params := SEQUENCE do
  let keyDerivationFunc ← component (AlgorithmIdentifier KDFs)
  let scheme ← component (AlgorithmIdentifier [])
  return {keyDerivationFunc, scheme}

/-- A.4: the scheme with keys of `dkLen` octets, a length that `keyLength` must not contradict. `KDFs` and
`meaning` are arguments, since other documents add to the set. -/
def Algorithm.pbes2 (KDFs : List Object) (meaning : Algorithm → Option Derivation) (L : Legacy) (a : Algorithm)
    (dkLen : Positive) : Option (EncryptionScheme Bytes) := do
  guard (a.algorithm = id_PBES2)
  let p ← Params.read KDFs (← a.parameters)
  let D ← meaning p.keyDerivationFunc
  guard (D.keyLength.all (· = dkLen))
  return (← p.scheme.encryption L dkLen).under (D.derive dkLen)

/-- A.5. -/
def Algorithm.pbmac1 (a : Algorithm) (dkLen : Positive) : Option (AuthenticationScheme Bytes) := do
  guard (a.algorithm = id_PBMAC1)
  let p ← Params.read KDFs (← a.parameters)
  let D ← p.keyDerivationFunc.derivation
  guard (D.keyLength.all (· = dkLen))
  return ((← p.scheme.prf).scheme dkLen).under (D.derive dkLen)

/-- C: the sets of algorithms. `PBKDF2Algorithms` is `KDFs`. -/
def PBES1Algorithms (L : Legacy) : List Object := (pbeWith L).map fun (id, _) => identified PBEParameter.read id
def PBES2Algorithms : List Object := [identified (Params.read KDFs) id_PBES2]
def PBMAC1Algorithms : List Object := [identified (Params.read KDFs) id_PBMAC1]

end Standards.Rfc8018Second
