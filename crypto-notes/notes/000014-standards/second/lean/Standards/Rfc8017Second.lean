import Standards.Field
import Standards.Fips180.Fast

/-!
# RFC 8017, PKCS #1 version 2.2 (November 2016), second text

The keys with any number of primes, the operations that take a private key, and the ASN.1 syntax with its DER
encoding. An operation that outputs an error gives `none`. `\xor` is `^^^` and `||` is `++`.
-/
namespace Standards.Rfc8017Second

/-! ## 2 Notation -/

/-- 2: a positive integer. -/
abbrev Positive := {x : Nat // 0 < x}

instance : CoeOut Positive Nat := ⟨Subtype.val⟩
instance (x : Positive) : NeZero x.val := ⟨Nat.ne_of_gt x.2⟩

/-- 2: `a == b (mod n)`. -/
abbrev Congruent (a b n : Int) : Prop := n ∣ a - b

/-- 2: `\lambda(n)`, from the primes of `n`. -/
def lambda (r : List Nat) : Nat := (r.map (· - 1)).foldr Nat.lcm 1

/-- 2: the lengths of an integer in bits and in octets, `modBits` and `k` for a modulus. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1
def octetLength (n : Nat) : Nat := ceilDiv (bitLength n) 8

/-! ## 3 Key types -/

/-- 3.1. -/
structure PublicKey where
  n : Positive
  e : Positive

/-- 3.1. -/
abbrev IsOddPrime (r : Nat) : Prop := 3 ≤ r ∧ ∀ d < r, d ∣ r → d = 1

/-- 3.1: `n` is the product of the `u ≥ 2` distinct odd primes `r_1, …, r_u`. -/
abbrev Factors (n : Nat) (r : List Nat) : Prop :=
  n = r.prod ∧ 2 ≤ r.length ∧ r.Nodup ∧ ∀ x ∈ r, IsOddPrime x

/-- 3.1: the conditions on `e`. -/
abbrev PublicKey.Fits (P : PublicKey) (r : List Nat) : Prop :=
  3 ≤ P.e.val ∧ P.e.val ≤ P.n.val - 1 ∧ Nat.gcd P.e (lambda r) = 1

/-- 3.1. -/
def PublicKey.Valid (P : PublicKey) : Prop := ∃ r, Factors P.n r ∧ P.Fits r

/-- 3.2: `(r_i, d_i, t_i)`. -/
structure Triplet where
  r : Positive
  d : Positive
  t : Positive

/-- 3.2: the second representation. -/
structure Quintuple where
  p : Positive
  q : Positive
  dP : Positive
  dQ : Positive
  qInv : Positive
  triplets : List Triplet

namespace Quintuple
variable (K : Quintuple)

/-- 3.2: `r_1, …, r_u`. -/
abbrev factors : List Nat := K.p :: K.q :: K.triplets.map (·.r)
abbrev u : Nat := K.triplets.length + 2
def r (i : Nat) (h : 1 ≤ i ∧ i ≤ K.u := by bound) : Nat := K.factors[i - 1]'(by bound)

/-- 3.2: triplet `i`, counted from 3. -/
def triplet (i : Nat) (h : 3 ≤ i ∧ i ≤ K.u := by bound) : Triplet := K.triplets[i - 3]'(by bound)

/-- 3.2: `R_i`. -/
def R (i : Nat) (h : 3 ≤ i ∧ i ≤ K.u := by bound) : Nat := (first (i - 1) K.factors).toList.prod

/-- 3.2: the bounds and congruences of the second representation. -/
abbrev Fits (e : Nat) : Prop :=
  K.dP.val < K.p ∧ K.dQ.val < K.q ∧ Congruent (e * K.dP) 1 (K.p - 1) ∧ Congruent (e * K.dQ) 1 (K.q - 1) ∧
  K.qInv.val < K.p ∧ Congruent (K.q * K.qInv) 1 K.p ∧
  ∀ i ∈ between 3 K.u,
    let T := K.triplet i i.2
    Congruent (e * T.d) 1 (T.r - 1) ∧ T.t.val < T.r ∧ Congruent (K.R i i.2 * T.t) 1 T.r

end Quintuple

/-- 3.2. -/
inductive PrivateKey
  | first (n d : Positive)
  | second (K : Quintuple)

/-- 3.2: the modulus, which the second representation gives by its factors. -/
def PrivateKey.n : PrivateKey → Nat
  | first n _ => n
  | second K => K.factors.prod

/-- 3.2: what a private key owes to the public key `P` and the primes `r` of its modulus. -/
def PrivateKey.Fits (P : PublicKey) (r : List Nat) : PrivateKey → Prop
  | first n d => n = P.n ∧ d.val < n ∧ Congruent (P.e * d) 1 (lambda r)
  | second K => K.factors = r ∧ K.Fits P.e

/-- 3.2: `K` is valid, with the corresponding public key `P`. -/
def PrivateKey.Valid (K : PrivateKey) (P : PublicKey) : Prop := ∃ r, Factors P.n r ∧ P.Fits r ∧ K.Fits P r

/-! ## 4 Data conversion primitives -/

/-- 4.1. -/
def I2OSP (x xLen : Nat) : Option (Vector Byte xLen) :=
  -- 1.
  if h : x ≥ 256 ^ xLen then none
  -- 2., 3.
  else some (bytesBE (.ofNatLT x (by rw [Nat.pow_mul]; exact Nat.lt_of_not_le h)))

/-- 4.2. -/
def OS2IP (X : Bytes) : Nat :=
  -- 1., 2., 3.
  natOfBytesBE X

/-! ## 5 Cryptographic primitives -/

/-- 5: `x^y mod n`. -/
def powMod (x y : Nat) (n : Positive) : Nat := (GF.ofNat n x ^ y).val

/-- 5.1.1. -/
def RSAEP (P : PublicKey) (m : Nat) : Option Nat :=
  -- 1.
  if ¬m ≤ P.n.val - 1 then none
  -- 2., 3.
  else some (powMod m P.e P.n)

/-- 5.1.2. -/
def RSADP (K : PrivateKey) (c : Nat) : Option Nat := Id.run do
  -- 1.
  if ¬c ≤ K.n - 1 then return none
  match K with
  -- 2a.
  | .first n d => return some (powMod c d n)
  -- 2b.
  | .second K =>
    -- i.
    let m₁ := powMod c K.dP K.p
    let m₂ := powMod c K.dQ K.q
    -- ii.
    let mᵢ (T : Triplet) := powMod c T.d T.r
    -- iii.
    let h := ((m₁ - m₂) * K.qInv) mod K.p
    -- iv.
    let mut m := m₂ + K.q * h.val
    -- v.
    let mut R := K.r 1
    for ⟨i, hi⟩ in between 3 K.u do
      let T := K.triplet i
      R := R * K.r (i - 1)
      let h := ((mᵢ T - m) * T.t) mod T.r
      m := m + R * h.val
    -- 3.
    return some m

/-- 5.2.1. -/
def RSASP1 (K : PrivateKey) (m : Nat) : Option Nat := Id.run do
  -- 1.
  if ¬m ≤ K.n - 1 then return none
  match K with
  -- 2a.
  | .first n d => return some (powMod m d n)
  -- 2b.
  | .second K =>
    -- 1.
    let s₁ := powMod m K.dP K.p
    let s₂ := powMod m K.dQ K.q
    -- 2.
    let sᵢ (T : Triplet) := powMod m T.d T.r
    -- 3.
    let h := ((s₁ - s₂) * K.qInv) mod K.p
    -- 4.
    let mut s := s₂ + K.q * h.val
    -- 5.
    let mut R := K.r 1
    for ⟨i, hi⟩ in between 3 K.u do
      let T := K.triplet i
      R := R * K.r (i - 1)
      let h := ((sᵢ T - s) * T.t) mod T.r
      s := s + R * h.val
    -- 3.
    return some s

/-- 5.2.2. -/
def RSAVP1 (P : PublicKey) (s : Nat) : Option Nat :=
  -- 1.
  if ¬s ≤ P.n.val - 1 then none
  -- 2., 3.
  else some (powMod s P.e P.n)

/-! ## The Distinguished Encoding Rules

The part of ITU-T X.690 (February 2021) that the types of Appendix C need. -/

/-- X.690 8.19.4: the first two arcs determine one number. -/
structure OID where
  X : Fin 3
  Y : Nat
  arcs : List Nat
  h : X < 2 → Y < 40 := by decide
  deriving DecidableEq

/-- `{ o a }`, the identifier `o` followed by the arc `a`. -/
def OID.child (o : OID) (a : Nat) : OID := {o with arcs := o.arcs ++ [a]}

/-- A value of a type of Appendix C, with its tag. `SEQUENCE OF` has the tag and the encoding of `SEQUENCE`. -/
inductive Value
  | integer (i : Int)
  | octetString (X : Bytes)
  | null
  | oid (o : OID)
  | sequence (components : List Value)
  | explicit (tag : Fin 31) (base : Value)

/-- X.690 8.1.3.4, 8.1.3.5, 10.1. -/
def lengthOctets (n : Nat) : Option Bytes :=
  if h : n ≤ 127 then some [.ofNatLT n (by omega)]
  else if h : octetLength n ≤ 126 then do
    some (.ofNatLT (0x80 + octetLength n) (by omega) :: (← I2OSP n (octetLength n)))
  else none

/-- X.690 8.1.1: identifier, length and contents octets. -/
def encoding (identifier : Byte) (contents : Bytes) : Option Bytes := do
  some (identifier :: (← lengthOctets contents.length) ++ contents)

/-- X.690 8.3: two's complement in the fewest octets. -/
def integerOctets (i : Int) : Bytes :=
  if -128 ≤ i ∧ i ≤ 127 then [.ofInt 8 i] else integerOctets (i / 256) ++ [.ofInt 8 i]
termination_by i.natAbs
decreasing_by omega

/-- X.690 8.19.2: base 128 in the fewest octets. `bit8` is `0x80` in all octets but the last. -/
def subidentifier (x : Nat) (bit8 : Byte := 0) : Bytes :=
  let octet := bit8 ||| .ofNat 8 (x mod 128)
  if x < 128 then [octet] else subidentifier (x / 128) 0x80 ++ [octet]
termination_by x
decreasing_by omega

mutual
/-- X.690 8.3, 8.7 with 10.2, 8.8, 8.19, 8.9, 8.10 and 8.14.3. -/
def Value.encode : Value → Option Bytes
  | integer i => encoding 0x02 (integerOctets i)
  | octetString X => encoding 0x04 X
  | null => encoding 0x05 []
  | oid o => encoding 0x06 (((o.X * 40 + o.Y) :: o.arcs).flatMap (subidentifier ·))
  | sequence components => do encoding 0x30 (← encodeAll components)
  | explicit tag base => do encoding (.ofNatLT (0xA0 + tag) (by omega)) (← base.encode)

def Value.encodeAll : List Value → Option Bytes
  | [] => some []
  | v :: vs => do some ((← v.encode) ++ (← encodeAll vs))
end

/-- The number of length octets at the head of a string, and the length that they give. -/
def readLength : Bytes → Option (Nat × Nat)
  | [] => none
  | initial :: X =>
    if initial ≤ 127 then some (1, initial.toNat)
    else if h : initial.toNat - 0x80 ≤ X.length then
      some (1 + (initial.toNat - 0x80), OS2IP (first (initial.toNat - 0x80) X))
    else none

/-- The subidentifiers in a string, after octets that have given `x`. -/
def readSubidentifiers (x : Nat) : Bytes → List Nat
  | [] => []
  | octet :: X =>
    if octet ≤ 127 then (128 * x + octet.toNat) :: readSubidentifiers 0 X
    else readSubidentifiers (128 * x + (octet.toNat - 0x80)) X

def readOID (X : Bytes) : Option OID :=
  match readSubidentifiers 0 X with
  | [] => none
  | z :: arcs =>
    if h : z < 80 then some ⟨⟨z / 40, by omega⟩, z % 40, arcs, by omega⟩ else some ⟨2, z - 80, arcs, by simp⟩

/-- The values encoded one after another in a string. Some strings that are not DER are read too. -/
def read : Bytes → Option (List Value)
  | [] => some []
  | identifier :: X => do
    let (s, n) ← readLength X
    if h : n ≤ (X.drop s).length then
      let contents := (first n (X.drop s)).toList
      let v : Value ←
        if identifier = 0x02 then some (.integer (BitVec.ofNat (8 * n) (OS2IP contents)).toInt)
        else if identifier = 0x04 then some (.octetString contents)
        else if identifier = 0x05 then some .null
        else if identifier = 0x06 then .oid <$> readOID contents
        else if identifier = 0x30 then .sequence <$> read contents
        else if h : 0xA0 ≤ identifier.toNat ∧ identifier.toNat ≤ 0xBE then do
          let [base] ← read contents | none
          some (.explicit ⟨identifier.toNat - 0xA0, by omega⟩ base)
        else none
      some (v :: (← read (X.drop (s + n))))
    else none
termination_by X => X.length
decreasing_by all_goals simp at *; omega

/-- An ASN.1 type. `ofValue` refuses what the type and the text's constraints on it exclude. -/
class Syntax (α : Type) where
  value : α → Value
  ofValue : Value → Option α
open Syntax

variable {α : Type} [Syntax α]

/-- The DER encoding of `a`. -/
def DER (a : α) : Option Bytes := (value a).encode

/-- The value whose DER encoding is `X`. -/
def decode (α : Type) [Syntax α] (X : Bytes) : Option α := do
  let [v] ← read X | none
  let a ← ofValue v
  if DER a = some X then some a else none

/-- X.690 11.5: a component `[tag] α DEFAULT default`. -/
def component [DecidableEq α] (tag : Fin 31) (default a : α) : List Value :=
  if a = default then [] else [.explicit tag (value a)]

def readComponent (tag : Fin 31) (default : α) : List Value → Option (α × List Value)
  | .explicit t v :: vs => if t = tag then do some (← ofValue v, vs) else some (default, .explicit t v :: vs)
  | vs => some (default, vs)

instance : Syntax Int where
  value := .integer
  ofValue | .integer i => some i | _ => none

instance : Syntax OID where
  value := .oid
  ofValue | .oid o => some o | _ => none

/-! ## A.1 RSA key representation -/

/-- C. -/
def pkcs_1 : OID := {X := 1, Y := 2, arcs := [840, 113549, 1, 1]}

/-- A.1, A.2.2. -/
def rsaEncryption : OID := pkcs_1.child 1

/-- A.1.1. -/
structure RSAPublicKey where
  modulus : Int
  publicExponent : Int

instance : Syntax RSAPublicKey where
  value K := .sequence [.integer K.modulus, .integer K.publicExponent]
  ofValue
    | .sequence [.integer n, .integer e] => some ⟨n, e⟩
    | _ => none

/-- A.1: an `INTEGER` as a component of a key of Section 3. -/
def positive (i : Int) : Option Positive := if h : 0 < i then some ⟨i.toNat, by omega⟩ else none

/-- A.1.1: the meanings of the fields. -/
def RSAPublicKey.key (K : RSAPublicKey) : Option PublicKey := do
  some ⟨← positive K.modulus, ← positive K.publicExponent⟩

/-- A.1.2. -/
structure OtherPrimeInfo where
  prime : Int
  exponent : Int
  coefficient : Int

instance : Syntax OtherPrimeInfo where
  value I := .sequence [.integer I.prime, .integer I.exponent, .integer I.coefficient]
  ofValue
    | .sequence [.integer r, .integer d, .integer t] => some ⟨r, d, t⟩
    | _ => none

/-- A.1.2. -/
abbrev OtherPrimeInfos := {infos : List OtherPrimeInfo // 1 ≤ infos.length}

instance : Syntax OtherPrimeInfos where
  value infos := .sequence (infos.val.map value)
  ofValue
    | .sequence vs => do
      let infos ← vs.mapM ofValue
      if h : _ then some ⟨infos, h⟩ else none
    | _ => none

/-- A.1.2. -/
abbrev Version.two_prime : Int := 0
abbrev Version.multi : Int := 1

/-- A.1.2. -/
structure RSAPrivateKey where
  version : Int
  modulus : Int
  publicExponent : Int
  privateExponent : Int
  prime1 : Int
  prime2 : Int
  exponent1 : Int
  exponent2 : Int
  coefficient : Int
  otherPrimeInfos : Option OtherPrimeInfos
  h : version = if otherPrimeInfos.isSome then Version.multi else Version.two_prime

instance : Syntax RSAPrivateKey where
  value K := .sequence ([K.version, K.modulus, K.publicExponent, K.privateExponent, K.prime1, K.prime2,
    K.exponent1, K.exponent2, K.coefficient].map .integer ++ (K.otherPrimeInfos.map value).toList)
  ofValue
    | .sequence (.integer v :: .integer n :: .integer e :: .integer d :: .integer p :: .integer q ::
        .integer dP :: .integer dQ :: .integer qInv :: rest) => do
      let others ← match rest with
        | [] => some none
        | [infos] => some <$> ofValue infos
        | _ => none
      if h : _ then some ⟨v, n, e, d, p, q, dP, dQ, qInv, others, h⟩ else none
    | _ => none

namespace RSAPrivateKey
variable (K : RSAPrivateKey)

/-- A.1.2: the information for `r_3, …, r_u`. -/
def infos : List OtherPrimeInfo := K.otherPrimeInfos.elim [] (·.val)

/-- A.1.2: the public key and both representations of the private key. -/
def publicKey : Option PublicKey := RSAPublicKey.key ⟨K.modulus, K.publicExponent⟩

def firstForm : Option PrivateKey := do some (.first (← positive K.modulus) (← positive K.privateExponent))

def secondForm : Option PrivateKey := do
  some (.second ⟨← positive K.prime1, ← positive K.prime2, ← positive K.exponent1, ← positive K.exponent2,
    ← positive K.coefficient,
    ← K.infos.mapM fun I => do some ⟨← positive I.prime, ← positive I.exponent, ← positive I.coefficient⟩⟩)

/-- A.1.2: `y` is `x mod n`, and `y` is `x^(-1) mod n`. -/
abbrev IsMod (y x n : Int) : Prop := 0 ≤ y ∧ y < n ∧ Congruent y x n
abbrev IsInverse (y x n : Int) : Prop := 0 ≤ y ∧ y < n ∧ Congruent (x * y) 1 n

/-- A.1.2: how the exponents and coefficients follow from `d` and the primes. Entry `j` is for `i = j + 3`. -/
abbrev Consistent : Prop :=
  IsMod K.exponent1 K.privateExponent (K.prime1 - 1) ∧ IsMod K.exponent2 K.privateExponent (K.prime2 - 1) ∧
  IsInverse K.coefficient K.prime2 K.prime1 ∧
  ∀ j : Fin K.infos.length,
    let I := K.infos[j]
    IsMod I.exponent K.privateExponent (I.prime - 1) ∧
    IsInverse I.coefficient (K.prime1 * K.prime2 * ((first j K.infos).toList.map (·.prime)).prod) I.prime

end RSAPrivateKey

/-! ## B.1 Hash functions -/

/-- B.1. -/
def id_md2 : OID := {X := 1, Y := 2, arcs := [840, 113549, 2, 2]}
def id_md5 : OID := {X := 1, Y := 2, arcs := [840, 113549, 2, 5]}
def id_sha1 : OID := {X := 1, Y := 3, arcs := [14, 3, 2, 26]}
def id_sha224 : OID := {X := 2, Y := 16, arcs := [840, 1, 101, 3, 4, 2, 4]}
def id_sha256 : OID := {X := 2, Y := 16, arcs := [840, 1, 101, 3, 4, 2, 1]}
def id_sha384 : OID := {X := 2, Y := 16, arcs := [840, 1, 101, 3, 4, 2, 2]}
def id_sha512 : OID := {X := 2, Y := 16, arcs := [840, 1, 101, 3, 4, 2, 3]}
def id_sha512_224 : OID := {X := 2, Y := 16, arcs := [840, 1, 101, 3, 4, 2, 5]}
def id_sha512_256 : OID := {X := 2, Y := 16, arcs := [840, 1, 101, 3, 4, 2, 6]}

/-- B.1: the hash function of FIPS 180 that an identifier names. -/
def hashFunction (id : OID) : Option Hash := List.lookup id [
  (id_sha1, Fips180.SHA1.bytes), (id_sha224, Fips180.SHA224.bytes), (id_sha256, Fips180.SHA256.bytes),
  (id_sha384, Fips180.SHA384.bytes), (id_sha512, Fips180.SHA512.bytes),
  (id_sha512_224, Fips180.SHA512_224.bytes), (id_sha512_256, Fips180.SHA512_256.bytes)]

/-- B.1: an `AlgorithmIdentifier` over a set of hash functions. The parameters are `NULL` or absent, and not
absent for MD2 and MD5. -/
structure HashIdentifier (set : List OID) where
  algorithm : OID
  parameters : Option Unit
  h : algorithm ∈ set ∧ (algorithm ∈ [id_md2, id_md5] → parameters = some ())
  deriving DecidableEq

instance {set : List OID} : Syntax (HashIdentifier set) where
  value a := .sequence (.oid a.algorithm :: (a.parameters.map fun _ => .null).toList)
  ofValue
    | .sequence [.oid id] => if h : _ then some ⟨id, none, h⟩ else none
    | .sequence [.oid id, .null] => if h : _ then some ⟨id, some (), h⟩ else none
    | _ => none

/-! ## B.2 Mask generation functions -/

/-- B.2. -/
abbrev MaskGenerationFunction := (mgfSeed : Bytes) → (maskLen : Nat) → Option (Vector Byte maskLen)

/-- B.2.1. -/
def MGF1 (Hash : Hash) (mgfSeed : Bytes) (maskLen : Nat) : Option (Vector Byte maskLen) :=
  have : NeZero Hash.L := ⟨by have := Hash.sizes; omega⟩
  -- 1.
  if h : maskLen > 2 ^ 32 * Hash.L ∨ mgfSeed.length + 4 ≥ Hash.max then none else
  -- 2., 3.
  let T := Vector.flatten <| .ofFn fun counter : Fin (ceilDiv maskLen Hash.L) =>
    let C := (I2OSP counter 4).get (by
      have := ceilDiv_le (m := maskLen) (n := Hash.L) (k := 2 ^ 32) (by omega); simp [I2OSP]; omega)
    Hash (mgfSeed ++ C) (by bound)
  -- 4.
  some (first maskLen T (by simpa using le_ceilDiv_mul maskLen Hash.L))

/-- B.2.1. -/
def id_mgf1 : OID := pkcs_1.child 8

/-! ## A.2 Scheme identification -/

/-- A.2.1. -/
def id_RSAES_OAEP : OID := pkcs_1.child 7

/-- A.2.1. -/
def OAEP_PSSDigestAlgorithms : List OID :=
  [id_sha1, id_sha224, id_sha256, id_sha384, id_sha512, id_sha512_224, id_sha512_256]

abbrev HashAlgorithm := HashIdentifier OAEP_PSSDigestAlgorithms

def sha1 : HashAlgorithm := ⟨id_sha1, some (), by decide⟩

/-- A.2.1: the set `PKCS1MGFAlgorithms` has one member. -/
inductive MaskGenAlgorithm
  | mgf1 (parameters : HashAlgorithm)
  deriving DecidableEq

instance : Syntax MaskGenAlgorithm where
  value | .mgf1 parameters => .sequence [.oid id_mgf1, value parameters]
  ofValue
    | .sequence [.oid id, parameters] => if id = id_mgf1 then .mgf1 <$> ofValue parameters else none
    | _ => none

def mgf1SHA1 : MaskGenAlgorithm := .mgf1 sha1

/-- A.2.1: the function that the identifier names. -/
def MaskGenAlgorithm.function : MaskGenAlgorithm → Option MaskGenerationFunction
  | mgf1 parameters => MGF1 <$> hashFunction parameters.algorithm

/-- A.2.1. -/
def id_pSpecified : OID := pkcs_1.child 9

abbrev EncodingParameters := Bytes

/-- A.2.1: the set `PKCS1PSourceAlgorithms` has one member. -/
inductive PSourceAlgorithm
  | pSpecified (parameters : EncodingParameters)
  deriving DecidableEq

instance : Syntax PSourceAlgorithm where
  value | .pSpecified parameters => .sequence [.oid id_pSpecified, .octetString parameters]
  ofValue
    | .sequence [.oid id, .octetString L] => if id = id_pSpecified then some (.pSpecified L) else none
    | _ => none

def emptyString : EncodingParameters := []
def pSpecifiedEmpty : PSourceAlgorithm := .pSpecified emptyString

/-- A.2.1. -/
structure RSAES_OAEP_params where
  hashAlgorithm : HashAlgorithm := sha1
  maskGenAlgorithm : MaskGenAlgorithm := mgf1SHA1
  pSourceAlgorithm : PSourceAlgorithm := pSpecifiedEmpty

instance : Syntax RSAES_OAEP_params where
  value a := .sequence (component 0 sha1 a.hashAlgorithm ++ component 1 mgf1SHA1 a.maskGenAlgorithm ++
    component 2 pSpecifiedEmpty a.pSourceAlgorithm)
  ofValue
    | .sequence vs => do
      let (hashAlgorithm, vs) ← readComponent 0 sha1 vs
      let (maskGenAlgorithm, vs) ← readComponent 1 mgf1SHA1 vs
      let (pSourceAlgorithm, []) ← readComponent 2 pSpecifiedEmpty vs | none
      some ⟨hashAlgorithm, maskGenAlgorithm, pSourceAlgorithm⟩
    | _ => none

/-- A.2.1: the options `Hash` and `MGF` and the label `L`. -/
def RSAES_OAEP_params.options (a : RSAES_OAEP_params) : Option (Hash × MaskGenerationFunction × Bytes) := do
  let .pSpecified L := a.pSourceAlgorithm
  some (← hashFunction a.hashAlgorithm.algorithm, ← a.maskGenAlgorithm.function, L)

/-- A.2.3. -/
def id_RSASSA_PSS : OID := pkcs_1.child 10

/-- A.2.3: the field is 1 in this version. -/
abbrev TrailerField := {i : Int // i = 1}

instance : Syntax TrailerField where
  value i := .integer i
  ofValue
    | .integer i => if h : _ then some ⟨i, h⟩ else none
    | _ => none

def trailerFieldBC : TrailerField := ⟨1, rfl⟩

/-- A.2.3. -/
structure RSASSA_PSS_params where
  hashAlgorithm : HashAlgorithm := sha1
  maskGenAlgorithm : MaskGenAlgorithm := mgf1SHA1
  saltLength : Int := 20
  trailerField : TrailerField := trailerFieldBC

instance : Syntax RSASSA_PSS_params where
  value a := .sequence (component 0 sha1 a.hashAlgorithm ++ component 1 mgf1SHA1 a.maskGenAlgorithm ++
    component 2 20 a.saltLength ++ component 3 trailerFieldBC a.trailerField)
  ofValue
    | .sequence vs => do
      let (hashAlgorithm, vs) ← readComponent 0 sha1 vs
      let (maskGenAlgorithm, vs) ← readComponent 1 mgf1SHA1 vs
      let (saltLength, vs) ← readComponent 2 20 vs
      let (trailerField, []) ← readComponent 3 trailerFieldBC vs | none
      some ⟨hashAlgorithm, maskGenAlgorithm, saltLength, trailerField⟩
    | _ => none

/-- A.2.3: the options `Hash`, `MGF` and `sLen`. -/
def RSASSA_PSS_params.options (a : RSASSA_PSS_params) : Option (Hash × MaskGenerationFunction × Nat) := do
  let .ofNat sLen := a.saltLength | none
  some (← hashFunction a.hashAlgorithm.algorithm, ← a.maskGenAlgorithm.function, sLen)

/-- A.2.4. -/
def md2WithRSAEncryption : OID := pkcs_1.child 2
def md5WithRSAEncryption : OID := pkcs_1.child 4
def sha1WithRSAEncryption : OID := pkcs_1.child 5
def sha224WithRSAEncryption : OID := pkcs_1.child 14
def sha256WithRSAEncryption : OID := pkcs_1.child 11
def sha384WithRSAEncryption : OID := pkcs_1.child 12
def sha512WithRSAEncryption : OID := pkcs_1.child 13
def sha512_224WithRSAEncryption : OID := pkcs_1.child 15
def sha512_256WithRSAEncryption : OID := pkcs_1.child 16

/-- A.2.4: the table, which gives the scheme's identifier for each hash function. -/
def signatureAlgorithms : List (OID × OID) := [
  (id_md2, md2WithRSAEncryption), (id_md5, md5WithRSAEncryption), (id_sha1, sha1WithRSAEncryption),
  (id_sha224, sha224WithRSAEncryption), (id_sha256, sha256WithRSAEncryption),
  (id_sha384, sha384WithRSAEncryption), (id_sha512, sha512WithRSAEncryption),
  (id_sha512_224, sha512_224WithRSAEncryption), (id_sha512_256, sha512_256WithRSAEncryption)]

/-- A.2.4. -/
def PKCS1_v1_5DigestAlgorithms : List OID :=
  [id_md2, id_md5, id_sha1, id_sha224, id_sha256, id_sha384, id_sha512, id_sha512_224, id_sha512_256]

abbrev DigestAlgorithm := HashIdentifier PKCS1_v1_5DigestAlgorithms

/-- A.2.4. -/
structure DigestInfo where
  digestAlgorithm : DigestAlgorithm
  digest : Bytes

instance : Syntax DigestInfo where
  value a := .sequence [value a.digestAlgorithm, .octetString a.digest]
  ofValue
    | .sequence [digestAlgorithm, .octetString digest] => do some ⟨← ofValue digestAlgorithm, digest⟩
    | _ => none

/-- A.2: an `AlgorithmIdentifier` over `PKCS1Algorithms`, where the parameters are always present. -/
inductive PKCS1Algorithm
  | null (algorithm : OID) (h : algorithm ∈ rsaEncryption :: signatureAlgorithms.map (·.2) := by decide)
  | RSAES_OAEP (parameters : RSAES_OAEP_params)
  | pSource (a : PSourceAlgorithm)
  | RSASSA_PSS (parameters : RSASSA_PSS_params)

instance : Syntax PKCS1Algorithm where
  value
    | .null algorithm _ => .sequence [.oid algorithm, .null]
    | .RSAES_OAEP parameters => .sequence [.oid id_RSAES_OAEP, value parameters]
    | .pSource a => value a
    | .RSASSA_PSS parameters => .sequence [.oid id_RSASSA_PSS, value parameters]
  ofValue
    | .sequence [.oid id, .null] => if h : _ then some (.null id h) else none
    | .sequence [.oid id, parameters] =>
      if id = id_RSAES_OAEP then .RSAES_OAEP <$> ofValue parameters
      else if id = id_RSASSA_PSS then .RSASSA_PSS <$> ofValue parameters
      else .pSource <$> ofValue (.sequence [.oid id, parameters])
    | _ => none

/-- A.2.1, A.2.3. -/
abbrev RSAES_AlgorithmIdentifier := PKCS1Algorithm
abbrev RSASSA_AlgorithmIdentifier := PKCS1Algorithm

def rSAES_OAEP_Default_Identifier : RSAES_AlgorithmIdentifier := .RSAES_OAEP ⟨sha1, mgf1SHA1, pSpecifiedEmpty⟩
def rSASSA_PSS_Default_Identifier : RSASSA_AlgorithmIdentifier :=
  .RSASSA_PSS ⟨sha1, mgf1SHA1, 20, trailerFieldBC⟩

/-! ## 9 Encoding methods for signatures with appendix -/

/-- 9.1.1. -/
def EMSA_PSS_ENCODE (Hash : Hash) (MGF : MaskGenerationFunction) (sLen : Nat) (M : Bytes) (emBits : Nat)
    (salt : RBG sLen) : Option (Vector Byte (ceilDiv emBits 8)) := do
  let emLen := ceilDiv emBits 8
  let hLen := Hash.L
  -- 1.
  if hM : M.length ≥ Hash.max then none else
  -- 2.
  let mHash := Hash M (by omega)
  -- 3.
  if h : emLen < hLen + sLen + 2 ∨ 8 + hLen + sLen ≥ Hash.max then none else
  -- 4.
  let salt ← salt
  -- 5.
  let M' : Vector Byte (8 + hLen + sLen) := Vector.replicate 8 (0x00 : Byte) ++ mHash ++ salt
  -- 6.
  let H := Hash M' (by bound)
  -- 7.
  let PS : Vector Byte (emLen - sLen - hLen - 2) := .replicate _ 0x00
  -- 8.
  let DB : Vector Byte (emLen - hLen - 1) := (PS ++ #v[(0x01 : Byte)] ++ salt).cast (by omega)
  -- 9.
  let dbMask ← MGF H (emLen - hLen - 1)
  -- 10.
  let maskedDB := DB ^^^ dbMask
  -- 11.
  let maskedDB := maskedDB.set 0 (maskedDB[0]'(by omega) &&& (0xFF : Byte) >>> (8 * emLen - emBits)) (by omega)
  -- 12., 13.
  some ((maskedDB ++ H ++ #v[(0xbc : Byte)]).cast (by omega))

/-- 9.2, for a hash function and its identifier. -/
def EMSA_PKCS1_v1_5_ENCODE (Hash : Hash) (id : {id // id ∈ PKCS1_v1_5DigestAlgorithms}) (M : Bytes)
    (emLen : Nat) : Option (Vector Byte emLen) := do
  -- 1.
  if hM : M.length ≥ Hash.max then none else
  let H := Hash M (by omega)
  -- 2.
  let T ← DER (DigestInfo.mk ⟨id, some (), id.2, fun _ => rfl⟩ H)
  let tLen := T.length
  -- 3.
  if h : emLen < tLen + 11 then none else
  -- 4.
  let PS : Vector Byte (emLen - tLen - 3) := .replicate _ 0xff
  -- 5., 6.
  some ((#v[(0x00 : Byte), 0x01] ++ PS ++ #v[(0x00 : Byte)] ++ first tLen T).cast (by omega))

/-! ## 7 Encryption schemes -/

/-- 7.1.2. -/
def RSAES_OAEP_DECRYPT (Hash : Hash) (MGF : MaskGenerationFunction) (K : PrivateKey) (C : Bytes)
    (L : Bytes := []) : Option Bytes := do
  let k := octetLength K.n
  let hLen := Hash.L
  -- 1a.
  if hL : L.length ≥ Hash.max then none else
  -- 1b.
  if C.length ≠ k then none else
  -- 1c.
  if hk : k < 2 * hLen + 2 then none else
  -- 2a.
  let c := OS2IP C
  -- 2b.
  let m ← RSADP K c
  -- 2c.
  let EM ← I2OSP m k
  -- 3a.
  let lHash := Hash L (by omega)
  -- 3b.
  let Y := EM[0]'(by omega)
  let maskedSeed := first hLen (EM.toList.drop 1)
  let maskedDB := first (k - hLen - 1) (EM.toList.drop (1 + hLen))
  -- 3c.
  let seedMask ← MGF maskedDB hLen
  -- 3d.
  let seed := maskedSeed ^^^ seedMask
  -- 3e.
  let dbMask ← MGF seed (k - hLen - 1)
  -- 3f.
  let DB := maskedDB ^^^ dbMask
  -- 3g.
  let lHash' := first hLen DB.toList
  let 0x01 :: M := (DB.toList.drop hLen).dropWhile (· = 0x00) | none
  if lHash ≠ lHash' ∨ Y ≠ 0x00 then none else
  -- 4.
  some M

/-- 7.2.2. -/
def RSAES_PKCS1_V1_5_DECRYPT (K : PrivateKey) (C : Bytes) : Option Bytes := do
  let k := octetLength K.n
  -- 1.
  if C.length ≠ k ∨ k < 11 then none else
  -- 2a.
  let c := OS2IP C
  -- 2b.
  let m ← RSADP K c
  -- 2c.
  let EM ← I2OSP m k
  -- 3.
  let 0x00 :: 0x02 :: rest := EM.toList | none
  let (PS, _ :: M) := rest.span (· ≠ 0x00) | none
  if PS.length < 8 then none else
  -- 4.
  some M

/-! ## 8 Signature schemes with appendix -/

/-- 8.1.1. -/
def RSASSA_PSS_SIGN (Hash : Hash) (MGF : MaskGenerationFunction) (sLen : Nat) (K : PrivateKey) (M : Bytes)
    (salt : RBG sLen) : Option (Vector Byte (octetLength K.n)) := do
  -- 1.
  let EM ← EMSA_PSS_ENCODE Hash MGF sLen M (bitLength K.n - 1) salt
  -- 2a.
  let m := OS2IP EM
  -- 2b.
  let s ← RSASP1 K m
  -- 2c., 3.
  I2OSP s (octetLength K.n)

/-- 8.2.1. -/
def RSASSA_PKCS1_V1_5_SIGN (Hash : Hash) (id : {id // id ∈ PKCS1_v1_5DigestAlgorithms}) (K : PrivateKey)
    (M : Bytes) : Option (Vector Byte (octetLength K.n)) := do
  -- 1.
  let EM ← EMSA_PKCS1_v1_5_ENCODE Hash id M (octetLength K.n)
  -- 2a.
  let m := OS2IP EM
  -- 2b.
  let s ← RSASP1 K m
  -- 2c., 3.
  I2OSP s (octetLength K.n)

/-- 8.2.2: `true` is "valid signature". -/
def RSASSA_PKCS1_V1_5_VERIFY (Hash : Hash) (id : {id // id ∈ PKCS1_v1_5DigestAlgorithms}) (P : PublicKey)
    (M S : Bytes) : Option Bool := do
  let k := octetLength P.n
  -- 1.
  if S.length ≠ k then return false
  -- 2a.
  let s := OS2IP S
  -- 2b.
  let some m := RSAVP1 P s | return false
  -- 2c.
  let some EM := I2OSP m k | return false
  -- 3.
  let EM' ← EMSA_PKCS1_v1_5_ENCODE Hash id M k
  -- 4.
  return EM = EM'

end Standards.Rfc8017Second
