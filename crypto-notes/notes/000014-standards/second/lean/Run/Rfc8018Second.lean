import Run.Rfc2104
import Standards.Rfc8018Second

/-! An error is given as `fail` and its number. Ciphers that the library lacks are given by a codebook, and hash
functions by a table. -/
namespace Run.Rfc8018Second
open Standards Standards.Rfc8018Second

def positive? : Value → Option Positive
  | .int (.ofNat n) => if h : 0 < n then some ⟨n, h⟩ else none
  | _ => none

def result {α : Type} (f : α → Value) : Result α → List Value
  | .ok a => [f a]
  | .error .derivedKeyTooLong => [.fail, .int 1]
  | .error .decryptionError => [.fail, .int 2]
  | .error .undefined => [.fail, .int 3]

def verdict (v : Verdict) : Value := .int (if v = .correct then 1 else 0)

/-- A cipher given by entries `label || input || output`, all of one length, and zero elsewhere. -/
def codebook {Key : Type} (book : Bytes) (label : Key → Bytes) (k : Nat) : BlockCipher Key k :=
  let find (K : Key) (X : Bytes) (swap : Bool) : Vector Byte k :=
    let n := (label K).length
    let hit := (blocks (n + 2 * k) book).findSome? fun e =>
      let (a, b) := (e.toList.drop n).splitAt k
      if e.toList.take n = label K ∧ (if swap then b else a) = X then vector? k (if swap then a else b) else none
    hit.getD (.replicate k 0)
  ⟨fun K X => find K X false, fun K X => find K X true⟩

/-- The label begins with a byte that names the cipher, then its parameter in two bytes. -/
def legacy (MD2 MD5 : Hash) (book : Bytes) : Option Legacy :=
  let tag (name : Byte) (x : Nat) (K : Bytes) : Bytes := name :: (bytesBE (n := 2) (.ofNat _ x)).toList ++ K
  if h : MD2.L = 16 ∧ MD5.L = 16 then some {
    MD2 := ⟨MD2, h.1⟩, MD5 := ⟨MD5, h.2⟩
    DES := codebook book (tag 1 0 ·.toList) 8, DES_EDE3 := codebook book (tag 3 0 ·.toList) 8
    RC2 := fun b => codebook book (tag 2 b ·.val) 8
    RC5_64 := fun r => codebook book (tag 5 r ·.val) 8, RC5_128 := fun r => codebook book (tag 6 r ·.val) 16}
  else none

/-- The hash function that is zero everywhere. -/
def zero : Hash := ⟨16, 16, 2 ^ 20, fun _ _ => .replicate 16 0, by decide⟩

def oid (components : X690.OID) : Value := ((X690.Value.oid components).encode).elim .fail .bytes
def optional {α : Type} (f : α → Value) (a : Option α) : Value := a.elim (.int (-1)) f
def algorithm (a : Algorithm) : List Value := [oid a.algorithm, optional (·.encode.elim .fail .bytes) a.parameters]

def reader {α : Type} (name : String) (type : Reader α) (f : α → List Value) : Op :=
  ("read-" ++ name, fun
    | [.bytes x] => some (((X690.Value.decode x).bind type).elim [.fail] f)
    | _ => none)

/-- Both operations of the scheme that the encoded identifier names. -/
def named (name : String) (scheme : Legacy → Algorithm → Positive → Option (EncryptionScheme Bytes)) : List Op :=
  let run (MD2 MD5 : Hash) : List Value → Option (List Value)
    | [.bytes a, dkLen, .bytes book, .bytes P, .int direction, .bytes X] => do
      let some E := do scheme (← legacy MD2 MD5 book) (← AlgorithmIdentifier [] (← X690.Value.decode a)) (← positive? dkLen)
        | some [.fail]
      some (result .bytes (if direction = 0 then E.encrypt P X else E.decrypt P X))
    | _ => none
  (name, run zero zero) :: (Rfc2104.family (name ++ "-MD2") (run · zero)).take 1 ++
    (Rfc2104.family (name ++ "-MD5") (run zero)).take 1

def kdf (F : KDF) : List Value → Option (List Value)
  | [.bytes P, .bytes S, c, dkLen] => do some (result (.bytes ·) (F P S (← positive? c) (← positive? dkLen)))
  | _ => none

/-- AES-CBC-Pad for the length of the key. -/
def aesScheme : (dkLen : Nat) → (IV : Bytes) → Option (EncryptionScheme (Vector Byte dkLen))
  | 16, IV => (CBC_Pad AES128 ·) <$> vector? 16 IV
  | 24, IV => (CBC_Pad AES192 ·) <$> vector? 16 IV
  | 32, IV => (CBC_Pad AES256 ·) <$> vector? 16 IV
  | _, _ => none

def ops : List Op :=
  Rfc2104.family "pbkdf1" (fun H => kdf (PBKDF1 H)) ++
  Rfc2104.family "pbkdf2" (fun H => kdf (PBKDF2 (HMAC H))) ++
  Rfc2104.family "derived-salt" (fun H => kdf (derivedSalt (PBKDF2 (HMAC H)))) ++
  Rfc2104.family "pbes1" (fun H => fun
    | [.bytes book, .bytes P, .bytes S, c, .int direction, .bytes X] => do
      let E := PBES1 H (codebook book (·.toList) 8) (← vector? 8 S) (← positive? c)
      some (result .bytes (if direction = 0 then E.encrypt P X else E.decrypt P X))
    | _ => none) ++
  Rfc2104.family "pbes2" (fun H => fun
    | [dkLen, .bytes IV, .bytes P, .bytes S, c, .int direction, .bytes X] => do
      let dkLen ← positive? dkLen
      let E := PBES2 (PBKDF2 (HMAC H)) (← aesScheme dkLen IV) S (← positive? c)
      some (result .bytes (if direction = 0 then E.encrypt P X else E.decrypt P X))
    | _ => none) ++
  Rfc2104.family "pbmac1" (fun H => fun
    | .int (.ofNat mac) :: dkLen :: .bytes P :: .bytes S :: c :: .bytes M :: T => do
      let dkLen ← positive? dkLen
      let G := (Rfc2104.hashes[mac]?).elim H (·.2)
      let A := PBMAC1 (PBKDF2 (HMAC H)) ((HMAC G).scheme dkLen) S (← positive? c)
      match T with
      | [] => some (result .bytes (A.generate P M))
      | [.bytes T] => some (result verdict (A.verify P M T))
      | _ => none
    | _ => none) ++
  named "id-pbes1" (fun L a _ => a.pbes1 L) ++ named "id-pbes2" (Algorithm.pbes2 KDFs (·.derivation)) ++ [
  ("id-pbmac1", fun
    | .bytes a :: dkLen :: .bytes P :: .bytes M :: T => do
      let some A := do (← AlgorithmIdentifier [] (← X690.Value.decode a)).pbmac1 (← positive? dkLen) | some [.fail]
      match T with
      | [] => some (result .bytes (A.generate P M))
      | [.bytes T] => some (result verdict (A.verify P M T))
      | _ => none
    | _ => none),
  ("aes-cbc-pad", fun
    | [.bytes K, .bytes IV, .int direction, .bytes X] => do
      let E ← aesScheme K.length IV
      let K ← vector? K.length K
      some (result .bytes (if direction = 0 then E.encrypt K X else E.decrypt K X))
    | _ => none),
  ("substring", fun
    | [.bytes X, .int (.ofNat i), .int (.ofNat j)] => if h : _ then some [.bytes (substring X i j h)] else some [.fail]
    | _ => none),
  ("int", fun
    | [.int (.ofNat i)] => if h : _ then some [.bytes (INT ⟨i, h⟩)] else some [.fail]
    | _ => none),
  ("pad", fun
    | [.int (.ofNat k), .bytes M] => if h : _ then some [.bytes (pad k M h)] else some [.fail]
    | _ => none),
  ("separate", fun
    | [.int (.ofNat k), .bytes EM] => if h : _ then some [(separate k EM h).elim .fail .bytes] else none
    | _ => none),
  ("effective-key-bits", fun
    | [] => some [(effectiveKeyBits none).elim .fail (.int ·)]
    | [.int v] => some [(effectiveKeyBits v).elim .fail (.int ·)]
    | _ => none),
  ("identifiers", fun _ => some <| ([nistAlgorithms, oiw, rsadsi, pkcs, pkcs_5, digestAlgorithm, encryptionAlgorithm,
    aes, id_PBKDF2, id_PBES2, id_PBMAC1] ++ (PBKDF2_PRFs ++ SupportingAlgorithms).map (·.id)).map oid),
  reader "PBKDF2-params" PBKDF2_params.read fun p =>
    p.salt.elim (fun S => [.bytes S]) algorithm ++ [.int p.iterationCount, optional (.int ·) p.keyLength] ++
      algorithm p.prf,
  reader "PBEParameter" PBEParameter.read fun p => [.bytes p.salt, .int p.iterationCount],
  reader "params" (Params.read KDFs) fun p => algorithm p.keyDerivationFunc ++ algorithm p.scheme,
  reader "RC2-CBC-Parameter" RC2_CBC_Parameter.read fun p => [optional .int p.rc2ParameterVersion, .bytes p.iv],
  reader "RC5-CBC-Parameters" RC5_CBC_Parameters.read fun p =>
    let b : Nat := p.blockSizeInBits.elim (·.val) (·.val)
    [.int p.rounds, .int b, (p.IV (b / 8)).elim .fail (.bytes ·)],
  reader "SupportingAlgorithms" (AlgorithmIdentifier SupportingAlgorithms) algorithm,
  reader "PBES2Algorithms" (AlgorithmIdentifier PBES2Algorithms) algorithm,
  reader "PBMAC1Algorithms" (AlgorithmIdentifier PBMAC1Algorithms) algorithm] ++
  (legacy zero zero []).toList.map fun L => reader "PBES1Algorithms" (AlgorithmIdentifier (PBES1Algorithms L)) algorithm

end Run.Rfc8018Second
