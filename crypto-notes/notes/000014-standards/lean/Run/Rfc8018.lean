import Run.Rfc2104
import Standards.Rfc8018.Fast

/-! A scheme is given by the encoding of its identifier. The last arguments are pairs of a question and an answer,
which stand for the functions that the library does not define. A question is the name of the function with its
parameters, then the key, if any, and the input. Other questions have the answer zero. -/
namespace Run.Rfc8018
open Standards Standards.X690 Standards.Rfc8018 Rfc2104
open Standards.Rfc8017 (Positive AlgorithmIdentifier)

instance (x) : Decidable (RecommendedSalt x) := by unfold RecommendedSalt; infer_instance
instance (c) : Decidable (RecommendedCount c) := by unfold RecommendedCount; infer_instance
instance (x : List (Bytes × Int × Positive)) : Decidable (RecommendedData x) := by unfold RecommendedData; infer_instance
instance (x : List (Bytes × Int)) : Decidable (RecommendedKeys x) := by unfold RecommendedKeys; infer_instance
instance (id) : Decidable (RecommendedEncryption id) := by unfold RecommendedEncryption; infer_instance
instance (id) : Decidable (RecommendedPBES id) := by unfold RecommendedPBES; infer_instance
instance (p : RC5_CBC_Parameters) : Decidable p.PermittedIV := by unfold RC5_CBC_Parameters.PermittedIV; infer_instance
instance (d : KeyDerivation) (n) : Decidable (d.PermittedLength n) := by unfold KeyDerivation.PermittedLength; infer_instance

def positive? (n : Nat) : Option Positive := if h : 0 < n then some ⟨n, h⟩ else none

def pairs : List Value → Option (List (Bytes × Bytes))
  | [] => some []
  | .bytes q :: .bytes a :: rest => ((q, a) :: ·) <$> pairs rest
  | _ => none

def positions : List Value → Option (List (Nat × Nat))
  | [] => some []
  | .int (.ofNat i) :: .int (.ofNat j) :: rest => ((i, j) :: ·) <$> positions rest
  | _ => none

def keyUses : List Value → Option (List (Bytes × Int))
  | [] => some []
  | .bytes K :: .int use :: rest => ((K, use) :: ·) <$> keyUses rest
  | _ => none

def dataUses : List Value → Option (List (Bytes × Int × Positive))
  | [] => some []
  | .bytes x :: .int operation :: .int (.ofNat n) :: rest => do some ((x, operation, ← positive? n) :: (← dataUses rest))
  | _ => none

def legacy (table : List (Bytes × Bytes)) : Legacy :=
  let ask (name : String) (n : Nat) (x : Bytes) : Vector Byte n :=
    (table.lookup (name.toList.map (.ofNat 8 ·.toNat) ++ x) >>= vector? n).getD (.replicate n 0)
  let cipher (name : String) {keyLen k : Nat} : BlockCipher keyLen k :=
    ⟨fun K X => ask name k (K ++ X), fun K X => ask (name ++ "-inverse") k (K ++ X)⟩
  { MD2 := ⟨16, 16, 2 ^ 61, fun M _ => ask "MD2" 16 M, by decide⟩
    MD5 := ⟨64, 16, 2 ^ 61, fun M _ => ask "MD5" 16 M, by decide⟩
    lengths := ⟨rfl, rfl⟩
    DES := cipher "DES", DES_EDE3 := cipher "DES-EDE3"
    RC2 _ bits := cipher s!"RC2-{bits}", RC5 _ rounds _ := cipher s!"RC5-{rounds}" }

def octets (x : Option Bytes) : Option (List Value) := some [x.elim .fail .bytes]

def kdf (KDF : KDF) : List Value → Option (List Value)
  | [.bytes P, .bytes S, .int (.ofNat c), .int (.ofNat dkLen)] => do
    octets ((·.toList) <$> KDF P S (← positive? c) (← positive? dkLen))
  | _ => none

def pbes1 (f : Hash → BlockCipher 8 8 → (P X : Bytes) → Vector Byte 8 → Positive → Option Bytes) :
    List Value → Option (List Value)
  | .bytes a :: .bytes P :: .bytes X :: table => do
    let L := legacy (← pairs table)
    octets do let (H, cipher, S, c) ← PBES1Algorithms L (← decode a); f H cipher P X S c
  | _ => none

def pbes2 (KDFs : AlgorithmIdentifier → Option KeyDerivation)
    (f : KDF → EncryptionScheme → (P X S : Bytes) → Positive → Option Bytes) : List Value → Option (List Value)
  | .bytes a :: .bytes P :: .bytes X :: table => do
    let L := legacy (← pairs table)
    octets do let (d, scheme) ← PBES2Algorithms KDFs (PBES2_Encs L) (← decode a); f d.KDF scheme P X d.S d.c
  | _ => none

/-- With a code as the last argument, the operation is verification. -/
def pbmac1 (KDFs : AlgorithmIdentifier → Option KeyDerivation) : List Value → Option (List Value)
  | .bytes a :: .bytes P :: .bytes M :: T =>
    match decode a >>= PBMAC1Algorithms KDFs PBMAC1_MACs, T with
    | none, _ => some [.fail]
    | some (d, scheme), [] => octets (PBMAC1_Generation d.KDF scheme P M d.S d.c)
    | some (d, scheme), [.bytes T] =>
      some [(PBMAC1_Verification d.KDF scheme P M T d.S d.c).elim .fail fun b => .int b.toNat]
    | _, _ => none
  | _ => none

def aes (dkLen : Nat) (IV : Bytes) : Option EncryptionScheme := do
  let IV ← vector? 16 IV
  [AES128_CBC_Pad IV, AES192_CBC_Pad IV, AES256_CBC_Pad IV].find? (·.dkLen.val = dkLen)

def withAES (f : KDF → EncryptionScheme → (P X S : Bytes) → Positive → Option Bytes) (H : Hash) :
    List Value → Option (List Value)
  | [.bytes P, .bytes S, .int (.ofNat c), .int (.ofNat dkLen), .bytes IV, .bytes X] => do
    octets (f (PBKDF2 (HMAC.PRF H)) (← aes dkLen IV) P X S (← positive? c))
  | _ => none

def blockLength (f : (k : Nat) → [BlockLength k] → Bytes → Option Bytes) : List Value → Option (List Value)
  | [.int 8, .bytes X] => octets (f 8 X)
  | [.int 16, .bytes X] => octets (f 16 X)
  | _ => none

/-- The encoding is read as a value of the type, whose fields are given. -/
def fields (α : Type) [Syntax α] (f : α → List Value) : List Value → Option (List Value)
  | [.bytes X] => some ((decode X).elim [.fail] f)
  | _ => none

def der {α : Type} [Syntax α] (a : α) : Value := (encode a).elim .fail .bytes
def optional (n : Option Positive) : Value := n.elim .fail (.int ·.val)

def ops : List Op := List.flatten [
  family "PBKDF1" fun H => kdf (PBKDF1 H),
  family "PBKDF2" fun H => kdf (PBKDF2 (HMAC.PRF H)),
  family "deterministicSalt" fun H => kdf (deterministicSalt (PBKDF2 (HMAC.PRF H))),
  family "keys" fun H => fun
    | .bytes P :: .bytes S :: .int (.ofNat c) :: .int (.ofNat dkLen) :: rest => do
      let (c, dkLen, x) := (← positive? c, ← positive? dkLen, ← positions rest)
      if h : _ then some ((keys (PBKDF2 (HMAC.PRF H)) P S c dkLen x h).elim [.fail] (·.map .bytes)) else some [.int (-1)]
    | _ => none,
  family "checkPassword" fun H => fun
    | [.bytes P, .bytes DK, .bytes S, .int (.ofNat c)] => do
      let dkLen ← positive? DK.length
      some [.bits [checkPassword (PBKDF2 (HMAC.PRF H)) P (dkLen := dkLen) (← vector? _ DK) S (← positive? c)]]
    | _ => none,
  -- The value, the length of the output and the two limits.
  family "concatenation" fun H => fun
    | [.int (.ofNat keyMax), .bytes key, .bytes text] =>
      if h : _ then
        let F := concatenation H keyMax h
        some [if h : _ then .bytes (F key text h).toList else .fail, .int F.hLen.val, .int F.keyMax, .int F.textMax]
      else some [.int (-1)]
    | _ => none,
  -- U_1, …, U_c and F.
  family "F" fun H => fun
    | [.bytes P, .bytes S, .int (.ofNat c), .int (.ofNat i)] => do
      let c ← positive? c
      if h : _ then some (((U (HMAC.PRF H) P S i h c).push (F (HMAC.PRF H) P S c i h)).toList.map fun x => .bytes (Vector.toList x))
      else some [.fail]
    | _ => none,
  family "PBES2-AES-Encryption" (withAES PBES2_Encryption),
  family "PBES2-AES-Decryption" (withAES PBES2_Decryption), [
  ("salt", fun | [.bytes x] => some [.bits [RecommendedSalt x]] | _ => none),
  ("count", fun | [.int (.ofNat c)] => some [.bits [RecommendedCount c]] | _ => none),
  ("criticalCount", fun | [] => some [.int criticalCount] | _ => none),
  ("data", fun x => do some [.bits [RecommendedData (← dataUses x)]]),
  ("different-keys", fun x => do some [.bits [RecommendedKeys (← keyUses x)]]),
  ("recommended-identifier", fields AlgorithmIdentifier fun a =>
    [.bits [RecommendedPBES a.algorithm], .bits [RecommendedEncryption a.algorithm]]),
  ("SupportingAlgorithms", fields AlgorithmIdentifier fun a => [.bits [SupportingAlgorithms a]]),
  ("keyLength", fun
    | [.bytes X, .int (.ofNat n)] => do some [.bits [(← decode X >>= PBKDF2Algorithms).PermittedLength (← positive? n)]]
    | _ => none),
  ("RC2-encoding", fun
    | [.int (.ofNat b)] => some ((RC2_CBC_Parameter.encoding b).elim [.fail] (·.toList.map .int))
    | _ => none),
  ("RC5-iv", fields RC5_CBC_Parameters fun p => [.bits [p.PermittedIV]]),
  ("substring", fun
    | [.bytes X, .int (.ofNat i), .int (.ofNat j)] => if h : _ then some [.bytes (substring X i j h)] else some [.fail]
    | _ => none),
  ("INT", fun | [.int (.ofNat i)] => if h : _ then some [.bytes (INT i h)] else some [.fail] | _ => none),
  ("PS", blockLength fun k _ M => some (PS k M)),
  ("separate", blockLength fun k _ => separate k),
  ("AES-CBC-Pad-encrypt", fun
    | [.bytes K, .bytes IV, .bytes M] => do
      let s ← aes K.length IV; octets (s.encrypt (← vector? _ K) M)
    | _ => none),
  ("AES-CBC-Pad-decrypt", fun
    | [.bytes K, .bytes IV, .bytes C] => do
      let s ← aes K.length IV; octets (s.decrypt (← vector? _ K) C)
    | _ => none),
  ("PBES1-Encryption", pbes1 PBES1_Encryption), ("PBES1-Decryption", pbes1 PBES1_Decryption),
  ("PBES2-Encryption", pbes2 PBKDF2Algorithms PBES2_Encryption),
  ("PBES2-Decryption", pbes2 PBKDF2Algorithms PBES2_Decryption),
  ("PBMAC1", pbmac1 PBKDF2Algorithms),
  ("RC2-CBC-Pad-range", fun
    | [.int (.ofNat dkLen), .int (.ofNat bits)] => do
      let dkLen ← positive? dkLen
      some [if h : _ then .int (RC2_CBC_Pad (legacy []) dkLen bits (.replicate 8 0) h).dkLen.val else .fail]
    | _ => none),
  ("RC5-CBC-Pad-range", fun
    | [.int (.ofNat dkLen), .int (.ofNat rounds)] => do
      let dkLen ← positive? dkLen
      some [if h : _ then .int (RC5_CBC_Pad 8 (legacy []) dkLen rounds (.replicate 8 0) h).dkLen.val else .fail]
    | _ => none),
  ("identifiers", fun
    | [] => some ([rsadsi, pkcs, pkcs_5, digestAlgorithm, encryptionAlgorithm, nistAlgorithms, oiw, Standards.Rfc8018.aes,
        id_PBKDF2, id_PBES2, id_PBMAC1, pbeWithMD2AndDES_CBC, pbeWithMD2AndRC2_CBC, pbeWithMD5AndDES_CBC,
        pbeWithMD5AndRC2_CBC, pbeWithSHA1AndDES_CBC, pbeWithSHA1AndRC2_CBC, id_hmacWithSHA1, id_hmacWithSHA224,
        id_hmacWithSHA256, id_hmacWithSHA384, id_hmacWithSHA512, id_hmacWithSHA512_224, id_hmacWithSHA512_256,
        desCBC, des_EDE3_CBC, rc2CBC, rc5_CBC_PAD, aes128_CBC_PAD, aes192_CBC_PAD, aes256_CBC_PAD].map
      fun id => (X690.Value.oid id).encode.elim .fail .bytes)
    | _ => none),
  ("PBKDF2-params", fields PBKDF2_params fun p => [der p.salt, .int p.iterationCount.val, optional p.keyLength, der p.prf]),
  ("PBKDF2-params-default", fun
    | [.bytes S, .int (.ofNat c)] => do some [der ({salt := .specified S, iterationCount := ← positive? c} : PBKDF2_params)]
    | _ => none),
  ("PBEParameter", fields PBEParameter fun p => [.bytes p.salt, .int p.iterationCount]),
  ("RC2-CBC-Parameter", fields RC2_CBC_Parameter fun p =>
    [p.rc2ParameterVersion.elim .fail .int, .bytes p.iv, p.effectiveKeyBits.elim .fail (.int ·)]),
  ("RC5-CBC-Parameters", fields RC5_CBC_Parameters fun p =>
    [.int p.rounds, .int p.blockSizeInBits, p.iv.elim .fail .bytes])]]

end Run.Rfc8018
