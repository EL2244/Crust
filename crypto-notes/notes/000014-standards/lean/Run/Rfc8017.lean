import Run.X690
import Run.Rfc2104
import Standards.Rfc8017.Requirements

/-! A key comes last: `n e`, `n d`, or `p q dP dQ qInv` followed by triplets. The name of an operation ends in
the mask generation function or the identifier of the hash function, and then the hash function. -/
namespace Run.Rfc8017
open Standards Standards.X690 Standards.Rfc8017

instance (a b n) : Decidable (Congruent a b n) := by unfold Congruent; infer_instance
instance (p) : Decidable (IsPrime p) := by unfold IsPrime; infer_instance
instance (n r) : Decidable (Factors n r) := by unfold Factors; infer_instance
instance (P : PublicKey) (r) : Decidable (P.Valid r) := by unfold PublicKey.Valid; infer_instance
instance (K : PrivateKey) (P r) : Decidable (K.Valid P r) := by
  cases K <;> unfold PrivateKey.Valid <;> infer_instance
instance (K : RSAPrivateKey) : Decidable K.Valid := by unfold RSAPrivateKey.Valid; infer_instance
instance (p : RSASSA_PSS_params) : Decidable (p.RecommendedMGF) := by unfold RSASSA_PSS_params.RecommendedMGF; infer_instance
instance (x) : Decidable (RSAES_OAEP_params.RecommendedUses x) := by unfold RSAES_OAEP_params.RecommendedUses; infer_instance
instance (x) : Decidable (RSASSA_PSS_params.RecommendedUses x) := by unfold RSASSA_PSS_params.RecommendedUses; infer_instance
instance (id) : Decidable (RecommendedDigest id) := by unfold RecommendedDigest; infer_instance
instance (a) : Decidable (RecommendedParameters a) := by unfold RecommendedParameters; infer_instance
instance (H B) : Decidable (RecommendedHashLength H B) := by unfold RecommendedHashLength; infer_instance
instance (x) : Decidable (RecommendedSchemes x) := by unfold RecommendedSchemes; infer_instance
instance (x) : Decidable (PermittedEncryptionSchemes x) := by unfold PermittedEncryptionSchemes; infer_instance
instance (s) : Decidable (PermittedSignatureScheme s) := by unfold PermittedSignatureScheme; infer_instance
instance (D : DigestInfo) : Decidable D.PermittedAlgorithm := by unfold DigestInfo.PermittedAlgorithm; infer_instance

/-- The schemes by the numbers of their sections. -/
def scheme : Value → Option Scheme
  | .int 71 => some .RSAES_OAEP
  | .int 72 => some .RSAES_PKCS1_v1_5
  | .int 81 => some .RSASSA_PSS
  | .int 82 => some .RSASSA_PKCS1_v1_5
  | _ => none

def nats (args : List Value) : Option (List Nat) := args.mapM fun | .int (.ofNat x) => some x | _ => none
def positive (args : List Value) : Option (List Positive) :=
  args.mapM fun | .int (.ofNat (x + 1)) => some ⟨x + 1, by omega⟩ | _ => none

def publicKey (args : List Value) : Option PublicKey := do
  let [n, e] ← positive args | none
  some ⟨n, e⟩

def triplets : List Positive → Option (List Triplet)
  | [] => some []
  | r :: d :: t :: rest => do some (⟨r, d, t⟩ :: (← triplets rest))
  | _ => none

def privateKey (args : List Value) : Option PrivateKey := do
  match ← positive args with
  | [n, d] => some (.first n d)
  | p :: q :: dP :: dQ :: qInv :: rest => some (.second ⟨p, q, dP, dQ, qInv, ← triplets rest⟩)
  | _ => none

def rbg (n : Nat) : Value → Option (RBG n)
  | .bytes x => some <$> vector? n x
  | .fail => some none
  | _ => none

def bool (p : Prop) [Decidable p] : Value := .int (if p then 1 else 0)
def int (x : Option Nat) : Value := x.elim .fail (.int ·)
def octets {n : Nat} (x : Option (Vector Byte n)) : Value := x.elim .fail (.bytes ·)
def der {α : Type} [Syntax α] (a : α) : Value := (encode a).elim .fail .bytes
def oid (o : OID) : Value := (X690.Value.oid o).encode.elim .fail .bytes
def ints (l : List Positive) : List Value := l.map (.int ·.val)

def shake (f : (M : Bits) → (d : Nat) → Vector Bool d) : MGF := fun X n =>
  some (bytesOfBitsLsb (f (bitsOfBytesLsb X) (8 * n)))

def hashes : List (String × Hash) := Rfc2104.hashes ++ [
  ("SHAKE128", .ofBitsLsb 168 32 (2 ^ 64) fun M _ => Fips202.SHAKE128 M 256),
  ("SHAKE256", .ofBitsLsb 136 64 (2 ^ 64) fun M _ => Fips202.SHAKE256 M 512)]

def family (name : String) (f : Hash → List Value → Option (List Value)) : List Op :=
  Rfc2104.family name f ++ (hashes.drop Rfc2104.hashes.length).map fun (s, H) => (name ++ "-" ++ s, f H)

/-- The last two refuse masks that are longer than the seed, and those that are not. -/
def masked (name : String) (f : MGF → Hash → List Value → Option (List Value)) : List Op :=
  (hashes.map (fun (s, H) => ("MGF1-" ++ s, MGF1 H)) ++ [
    ("SHAKE128", shake Fips202.SHAKE128), ("SHAKE256", shake Fips202.SHAKE256),
    ("short", fun X n => if n > X.length then none else shake Fips202.SHAKE128 X n),
    ("long", fun X n => if n > X.length then shake Fips202.SHAKE128 X n else none)]).flatMap
  fun (s, MGF) => family (name ++ "-" ++ s) (f MGF)

def identified (name : String) (f : OID → Hash → List Value → Option (List Value)) : List Op :=
  [("md2", id_md2), ("md5", id_md5), ("sha1", id_sha1), ("sha224", id_sha224), ("sha256", id_sha256),
    ("sha384", id_sha384), ("sha512", id_sha512), ("sha512224", id_sha512_224), ("sha512256", id_sha512_256),
    ("sha3224", [2, 16, 840, 1, 101, 3, 4, 2, 7]), ("sha3256", [2, 16, 840, 1, 101, 3, 4, 2, 8]),
    ("sha3384", [2, 16, 840, 1, 101, 3, 4, 2, 9]), ("sha3512", [2, 16, 840, 1, 101, 3, 4, 2, 10]), ("none", [])].flatMap
  fun (s, id) => family (name ++ "-" ++ s) (f id)

/-- `H` with the value `d` on the empty string, for vectors that give the hash value and not the message. -/
def given (H : Hash) (d : Bytes) : Option Hash := do
  let d ← vector? H.L d
  some {H with hash M h := if M = [] then d else H M h}

/-- The digest of the empty string, and a mask of 40 octets from it. -/
def options (H : Hash) (MGF : MGF) : List Value :=
  [.bytes (H [] (by have := H.sizes; bound)), octets (MGF [] 40)]

def plain : List Op := [
  ("lengths", fun | [.int (.ofNat n)] => some [.int (modBits n), .int (k n)] | _ => none),
  ("congruent", fun | [.int a, .int b, .int (.ofNat n)] => some [bool (a ≡ b modulo n)] | _ => none),
  ("lambda", fun r => do some [.int (lambda (← nats r))]),
  ("Factors", fun | .int (.ofNat n) :: r => do some [bool (Factors n (← nats r))] | _ => none),
  ("Valid", fun
    | n :: e :: .int (.ofNat u) :: args => do
      let (P, r, K) := (← publicKey [n, e], ← nats (args.take u), ← privateKey (args.drop u))
      some [bool (P.Valid r), bool (K.Valid P r)]
    | _ => none),
  ("SecondForm", fun args => do
    let .second K ← privateKey args | none
    some (.int (PrivateKey.second K).n :: .int K.u :: (between 1 K.u).map (fun i => .int (K.r i).val) ++
      (between 3 K.u).flatMap fun i => [.int (K.d i).val, .int (K.t i).val, .int (K.R i)])),
  -- The components with the index `i`, where it is in their range.
  ("SecondForm-index", fun
    | .int (.ofNat i) :: args => do
      let .second K ← privateKey args | none
      some [if h : _ then .int (K.r i h).val else .fail, if h : _ then .int (K.d i h).val else .fail,
        if h : _ then .int (K.t i h).val else .fail, if h : _ then .int (K.R i h) else .fail]
    | _ => none),
  ("I2OSP", fun | [.int (.ofNat x), .int (.ofNat n)] => some [octets (I2OSP x n)] | _ => none),
  ("OS2IP", fun | [.bytes X] => some [.int (OS2IP X)] | _ => none),
  ("RSAEP", fun | .int (.ofNat m) :: P => do some [int (RSAEP (← publicKey P) m)] | _ => none),
  ("RSAVP1", fun | .int (.ofNat s) :: P => do some [int (RSAVP1 (← publicKey P) s)] | _ => none),
  ("RSADP", fun | .int (.ofNat c) :: K => do some [int (RSADP (← privateKey K) c)] | _ => none),
  ("RSASP1", fun | .int (.ofNat m) :: K => do some [int (RSASP1 (← privateKey K) m)] | _ => none),
  ("RSAES-PKCS1-V1_5-ENCRYPT", fun
    | .bytes M :: PS :: P => do
      let P ← publicKey P
      let PS ← rbg _ PS
      if h : _ then some [octets (RSAES_PKCS1_V1_5_ENCRYPT P M PS h)] else some [.int 0]
    | _ => none),
  ("RSAES-PKCS1-V1_5-DECRYPT", fun
    | .bytes C :: K => do some [(RSAES_PKCS1_V1_5_DECRYPT (← privateKey K) C).elim .fail .bytes]
    | _ => none),
  ("clearLeft", fun
    | [.int (.ofNat b), .bytes X] => do
      if h : _ then some [.bytes (clearLeft b (← vector? X.length X) h)] else none
    | _ => none),
  ("RSAPublicKey", fun
    | [.bytes X] => some ((decode X).elim [.fail] fun P : PublicKey => ints [P.n, P.e])
    | P => do some [der (← publicKey P)]),
  ("RSAPrivateKey", fun
    | [.bytes X] => do
      let some (K : RSAPrivateKey) := decode X | some [.fail]
      let (P, .first n d, S) := (K.publicKey, K.firstForm, K.secondForm) | none
      some (.int K.version :: ints ([P.n, P.e, n, d, S.p, S.q, S.dP, S.dQ, S.qInv] ++
        S.triplets.flatMap fun T => [T.r, T.d, T.t]))
    | _ => none),
  ("RSAPrivateKey-Valid", fun args => do
    let n :: e :: d :: p :: q :: dP :: dQ :: qInv :: rest ← positive args | none
    some [bool (RSAPrivateKey.Valid ⟨n, e, d, p, q, dP, dQ, qInv, ← triplets rest⟩)]),
  ("DigestInfo", fun
    | [.bytes X] => some ((decode X).elim [.fail] fun D : DigestInfo => [der D.digestAlgorithm, .bytes D.digest])
    | _ => none),
  ("identifiers", fun
    | [] => some ([pkcs_1, rsaEncryption, id_RSAES_OAEP, id_mgf1, id_pSpecified, id_RSASSA_PSS].map oid ++
      PKCS1_v1_5DigestAlgorithms.flatMap fun (a, b) => [oid a, oid b])
    | _ => none),
  ("defaults", fun
    | [] => some ([rsaEncryption.identifier, sha1, mgf1SHA1, pSpecifiedEmpty, rSAES_OAEP_Default_Identifier,
      rSASSA_PSS_Default_Identifier].map der ++ [der ({} : RSAES_OAEP_params), der ({} : RSASSA_PSS_params)])
    | _ => none),
  ("PKCS1Algorithms", fun
    | [.bytes X] => some [(decode X).elim .fail fun a => bool (PKCS1Algorithms a)]
    | _ => none),
  ("DigestAlgorithm", fun
    | [.bytes X] => some [(decode X).elim .fail fun a => bool (DigestAlgorithm a)]
    | _ => none),
  ("recommended-identifier", fun
    | [.bytes X] => do
      let a : AlgorithmIdentifier ← decode X
      some [bool (RecommendedDigest a.algorithm), bool (RecommendedParameters a)]
    | _ => none),
  ("recommended-MGF", fun
    | [.bytes X] => do let p : RSASSA_PSS_params ← decode X; some [bool p.RecommendedMGF]
    | _ => none),
  ("recommended-OAEP-uses", fun x => do
    some [bool (RSAES_OAEP_params.RecommendedUses (← x.mapM fun | .bytes X => decode X | _ => none))]),
  ("recommended-PSS-uses", fun x => do
    some [bool (RSASSA_PSS_params.RecommendedUses (← x.mapM fun | .bytes X => decode X | _ => none))]),
  ("RSAES-OAEP-params", fun
    | [.bytes X] => some ((decode X >>= RSAES_OAEP_params.options).elim [.fail] fun (H, MGF, L) =>
      options H MGF ++ [.bytes L])
    | _ => none),
  ("RSASSA-PSS-params-integers", fun
    | [.bytes X] => some ((decode X).elim [.fail] fun p : RSASSA_PSS_params => [.int p.saltLength, .int p.trailerField])
    | _ => none),
  ("RSASSA-PSS-params", fun
    | [.bytes X] => some ((decode X >>= RSASSA_PSS_params.options).elim [.fail] fun (H, MGF, sLen) =>
      options H MGF ++ [.int sLen])
    | [.int saltLength, .int trailerField] => some [der ({saltLength, trailerField} : RSASSA_PSS_params)]
    | _ => none)]

def choices : List Op := [
  ("schemes", fun x => do
    let x ← x.mapM scheme
    some ([bool (RecommendedSchemes x), bool (PermittedEncryptionSchemes x)] ++ x.map fun s => bool (PermittedSignatureScheme s))),
  ("DigestInfo-algorithm", fun
    | [.bytes X] => do let D : DigestInfo ← decode X; some [bool D.PermittedAlgorithm]
    | _ => none),
  -- Functions with outputs of two and five zero octets stand for MD2 and MD5.
  ("RSASSA-PKCS1-v1_5-options", fun
    | [.bytes X] => do
      let (MD2, MD5) := (← Rfc2104.table 64 2 1000 [], ← Rfc2104.table 64 5 1000 [])
      some ((decode X >>= RSASSA_PKCS1_v1_5.options MD2 MD5).elim [.fail] fun (H, id) =>
        [.bytes (H [] (by have := H.sizes; bound)), oid id])
    | _ => none)]

def ops : List Op := List.flatten [plain, choices,
  family "recommended-length" (fun H => fun
    | [.int (.ofNat B)] => some [bool (RecommendedHashLength H B)]
    | _ => none),
  family "typical-salt-lengths" (fun H => fun
    | [] => some ((typicalSaltLengths H).map fun n : Nat => .int n)
    | _ => none),
  family "MGF1" (fun H => fun
    | [.bytes X, .int (.ofNat n)] => some [octets (MGF1 H X n)]
    | _ => none),
  masked "RSAES-OAEP-ENCRYPT" (fun MGF H => fun
    | [.bytes M, .bytes L, seed, n, e] => do
      some [octets (RSAES_OAEP_ENCRYPT H MGF (← publicKey [n, e]) M L (← rbg _ seed))]
    | [.bytes M, seed, n, e] => do
      some [octets (RSAES_OAEP_ENCRYPT H MGF (← publicKey [n, e]) M (seed := ← rbg _ seed))]
    | _ => none),
  masked "RSAES-OAEP-DECRYPT" (fun MGF H => fun
    | .bytes C :: .bytes L :: K => do some [(RSAES_OAEP_DECRYPT H MGF (← privateKey K) C L).elim .fail .bytes]
    | .bytes C :: K => do some [(RSAES_OAEP_DECRYPT H MGF (← privateKey K) C).elim .fail .bytes]
    | _ => none),
  masked "EMSA-PSS-ENCODE" (fun MGF H => fun
    | [.int (.ofNat sLen), .bytes M, .int (.ofNat emBits), salt] =>
      if h : _ then do some [octets (EMSA_PSS_ENCODE H MGF sLen M emBits (← rbg _ salt) h)] else some [.int (-1)]
    | _ => none),
  masked "EMSA-PSS-VERIFY" (fun MGF H => fun
    | [.int (.ofNat sLen), .bytes M, .int (.ofNat emBits), .bytes EM] =>
      if h : _ then do some [bool (EMSA_PSS_VERIFY H MGF sLen M emBits (← vector? _ EM) h)] else some [.int (-1)]
    | _ => none),
  masked "RSASSA-PSS-SIGN" (fun MGF H => fun
    | .int (.ofNat sLen) :: .bytes M :: salt :: K =>
      if h : _ then do some [octets (RSASSA_PSS_SIGN H MGF sLen (← privateKey K) M (← rbg _ salt) h)] else some [.int (-1)]
    | _ => none),
  masked "RSASSA-PSS-VERIFY" (fun MGF H => fun
    | .int (.ofNat sLen) :: .bytes M :: .bytes S :: P =>
      if h : _ then do some [bool (RSASSA_PSS_VERIFY H MGF sLen (← publicKey P) M S h)] else some [.int (-1)]
    | _ => none),
  masked "digest-PSS-SIGN" (fun MGF H => fun
    | .int (.ofNat sLen) :: .bytes d :: salt :: K => do
      let H ← given H d
      if h : _ then some [octets (RSASSA_PSS_SIGN H MGF sLen (← privateKey K) [] (← rbg _ salt) h)] else none
    | _ => none),
  masked "digest-PSS-VERIFY" (fun MGF H => fun
    | .int (.ofNat sLen) :: .bytes d :: .bytes S :: P => do
      let H ← given H d
      if h : _ then some [bool (RSASSA_PSS_VERIFY H MGF sLen (← publicKey P) [] S h)] else none
    | _ => none),
  identified "EMSA-PKCS1-v1_5-ENCODE" (fun id H => fun
    | [.bytes M, .int (.ofNat emLen)] => some [octets (EMSA_PKCS1_v1_5_ENCODE H id M emLen)]
    | _ => none),
  identified "RSASSA-PKCS1-V1_5-SIGN" (fun id H => fun
    | .bytes M :: K => do some [octets (RSASSA_PKCS1_V1_5_SIGN H id (← privateKey K) M)]
    | _ => none),
  identified "RSASSA-PKCS1-V1_5-VERIFY" (fun id H => fun
    | .bytes M :: .bytes S :: P => do some [(RSASSA_PKCS1_V1_5_VERIFY H id (← publicKey P) M S).elim .fail (bool ·)]
    | _ => none)]

end Run.Rfc8017
