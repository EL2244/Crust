import Standards.Rfc9380
import Standards.Sec1

/-!
# RFC 9591, The FROST Protocol for Two-Round Schnorr Signatures (June 2024), second text

Every element that the protocol computes is a linear combination of other elements, and every check says that such a
combination is the identity. This text writes the combinations as formal sums, gives scalars in closed form, and
compares elements by their serializations only.
-/
namespace Standards.Rfc9591Second
open Rfc7748
open Rfc8032 (ascii)

/-- 3: the errors that the text names, and the other ways in which a function can stop. -/
inductive Error
  | invalidParameters | invalidParticipant
  | identity | malformed | tooLong | noRandomness
  | unsorted | notCommitted | invalidSignature
  deriving DecidableEq

def orError {α : Type} (e : Error) : Option α → Except Error α
  | some x => .ok x
  | none => .error e

/-! ## 3 Cryptographic dependencies -/

/-- 3.1: the order of the bytes of a number. -/
inductive Endian | little | big

def Endian.number : Endian → Bytes → Nat
  | little => natOfBytesLE
  | big => natOfBytesBE

def Endian.bytes {n : Nat} : Endian → BitVec (8 * n) → Vector Byte n
  | little => bytesLE
  | big => bytesBE

/-- 3.1: a group of prime order `p`. `name` is the encoding, which the identity does not have. -/
structure Group where
  p : Nat
  Element : Type
  I : Element
  add : Element → Element → Element
  times : Nat → Element → Element
  B : Element
  (Ne Ns : Nat)
  name : Element → Option (Vector Byte Ne)
  named : Vector Byte Ne → Option Element
  endian : Endian
  [nonzero : NeZero p]
  fits : p ≤ 2 ^ (8 * Ns)

attribute [instance] Group.nonzero

namespace Group
variable (G : Group)

/-- 3.1. -/
abbrev Scalar := GF G.p

abbrev NonZeroScalar := {x : G.Scalar // x ≠ 0}

/-- 3.1: the formal sum `k₁ A₁ + k₂ A₂ + …`. -/
abbrev Sum := List (G.Scalar × G.Element)

variable {G}

def Sum.value (s : G.Sum) : G.Element := (s.map fun (k, A) => G.times k.val A).foldr G.add G.I

def Sum.Vanishes (s : G.Sum) : Prop := G.name s.value = none

instance (s : G.Sum) : Decidable s.Vanishes := inferInstanceAs (Decidable (_ = _))

/-- 3.1: `ScalarBaseMult`. -/
def base (k : G.Scalar) : G.Element := Sum.value [(k, G.B)]

/-- 3.1: `A == B`. -/
def Same (A B : G.Element) : Prop := G.name A = G.name B

instance (A B : G.Element) : Decidable (Same A B) := inferInstanceAs (Decidable (_ = _))

def serializeElement (A : G.Element) : Except Error (Vector Byte G.Ne) := orError .identity (G.name A)

def deserializeElement (buf : Bytes) : Except Error G.Element :=
  if h : buf.length = G.Ne then orError .malformed (G.named (first G.Ne buf)) else throw .malformed

def serializeScalar (s : G.Scalar) : Vector Byte G.Ns :=
  G.endian.bytes (.ofNatLT s.val (Nat.lt_of_lt_of_le s.isLt G.fits))

def deserializeScalar (buf : Bytes) : Except Error G.Scalar :=
  if buf.length = G.Ns then orError .malformed (GF.ofNat? G.p (G.endian.number buf)) else throw .malformed

end Group

open Group

/-- 3.2: what H1, H2 and H3 are used for. -/
inductive Use | rho | chal | nonce

def Use.label : Use → Bytes
  | rho => ascii "rho"
  | chal => ascii "chal"
  | nonce => ascii "nonce"

/-- 3.2, 6: a ciphersuite. A hash function gives `none` on an input beyond its limit. A verifier reads `R` and `PK`
with `point` and multiplies the group equation by `cofactor`. -/
structure Suite extends Group where
  contextString : Bytes
  Nh : Nat
  H : Bytes → Option (Vector Byte Nh)
  toScalar : Use → Bytes → Option (GF p)
  point : Vector Byte Ne → Option Element
  cofactor : Nat

namespace Suite
variable (S : Suite)

/-- 3.2: H1, H2 and H3. -/
def scalar (u : Use) (m : Bytes) : Except Error S.Scalar := orError .tooLong (S.toScalar u m)

/-- 3.2, 7.6: H4 with the label "msg", H5 with "com", and a pre-hash with any other. -/
def digest (label : String) (m : Bytes) : Except Error (Vector Byte S.Nh) :=
  orError .tooLong (S.H (S.contextString ++ ascii label ++ m))

/-! ## 4 Helper functions -/

/-- 4.1. -/
def nonce (secret : S.Scalar) (random : RBG 32) : Except Error S.Scalar := do
  S.scalar .nonce ((← orError .noRandomness random) ++ serializeScalar secret)

end Suite

section
variable {p : Nat} [NeZero p]

/-- 4.2, C.1.1: the value at `x` of the polynomial with the coefficients `a₀, a₁, …`. -/
def evaluate (a : List (GF p)) (x : GF p) : GF p := (a.zipIdx.map fun (aⱼ, j) => aⱼ * x ^ j).sum

/-- 4.2: the value at 0 of the polynomial of least degree that is 1 at `x` and 0 at the other elements of `L`. -/
def lagrange (L : List (GF p)) (x : GF p) : Except Error (GF p) :=
  if x ∈ L ∧ L.Nodup then pure ((L.erase x).map fun y => y / (y - x)).prod else throw .invalidParameters

end

/-- 4.3: an entry of `commitment_list`, with the hiding and the binding nonce commitment. -/
structure Commitment (G : Group) where
  id : G.NonZeroScalar
  (D E : G.Element)

section
variable {G : Group}

/-- 4.3. -/
def Ascending (l : List (Commitment G)) : Prop := l.Pairwise fun a b => a.id.val.val ≤ b.id.val.val

instance (l : List (Commitment G)) : Decidable (Ascending l) := inferInstanceAs (Decidable (l.Pairwise _))

def Commitment.encode (c : Commitment G) : Except Error (Vector Byte (G.Ns + G.Ne + G.Ne)) := do
  return serializeScalar c.id.val ++ (← serializeElement c.D) ++ (← serializeElement c.E)

def encodeAll (l : List (Commitment G)) : Except Error Bytes := (·.flatMap (·.toList)) <$> l.mapM (·.encode)

def identifiers (l : List (Commitment G)) : List G.NonZeroScalar := l.map (·.id)

/-- 4.3: a list of binding factors as a partial function. -/
def factorIn (l : List (G.NonZeroScalar × G.Scalar)) (i : G.NonZeroScalar) : Except Error G.Scalar :=
  orError .invalidParticipant (l.lookup i)

/-- 4.5: `∑ (Dᵢ + ρᵢ Eᵢ)`. -/
def groupCommitment (l : List (Commitment G)) (ρ : G.NonZeroScalar → Except Error G.Scalar) : Except Error G.Sum :=
  List.flatten <$> l.mapM fun c => do return [(1, c.D), (← ρ c.id, c.E)]

end

/-- 4.6: the challenge for serialized elements. -/
def Suite.challengeOf (S : Suite) (R PK : Vector Byte S.Ne) (msg : Bytes) : Except Error S.Scalar :=
  S.scalar .chal (R ++ PK ++ msg)

def Suite.challenge (S : Suite) (R PK : S.Element) (msg : Bytes) : Except Error S.Scalar := do
  S.challengeOf (← serializeElement R) (← serializeElement PK) msg

/-- 4.4: the public inputs that the functions of 4.4 to 5.3 share. -/
structure Session (S : Suite) where
  PK : S.Element
  msg : Bytes
  commitments : List (Commitment S.toGroup)
  ascending : Ascending commitments

namespace Session
variable {S : Suite} (σ : Session S)

/-- 4.4: `rho_input_prefix`. -/
def transcript : Except Error (Vector Byte (S.Ne + S.Nh + S.Nh)) := do
  return (← serializeElement σ.PK) ++ (← S.digest "msg" σ.msg) ++ (← S.digest "com" (← encodeAll σ.commitments))

/-- 4.4: the binding factor of a participant. -/
def factor (i : S.NonZeroScalar) : Except Error S.Scalar := do
  let t ← σ.transcript
  if i ∈ identifiers σ.commitments then S.scalar .rho (t ++ serializeScalar i.val) else throw .invalidParticipant

/-- 4.4: `binding_factor_list`. -/
def factors : Except Error (List (S.NonZeroScalar × S.Scalar)) := do
  let _ ← σ.transcript
  (identifiers σ.commitments).mapM fun i => do return (i, ← σ.factor i)

/-- 4.5. -/
def R : Except Error S.Element := do
  let _ ← σ.transcript
  Sum.value <$> groupCommitment σ.commitments σ.factor

/-- 5.2: the product of the challenge and the interpolating value. -/
def weight (i : S.NonZeroScalar) : Except Error S.Scalar := do
  return (← S.challenge (← σ.R) σ.PK σ.msg) * (← lagrange ((identifiers σ.commitments).map (·.val)) i)

end Session

/-! ## 5 Two-round FROST signing protocol -/

/-- 5: MIN_PARTICIPANTS and MAX_PARTICIPANTS. -/
structure Threshold (p : Nat) where
  (min max : Nat)
  bounds : 0 < min ∧ min ≤ max ∧ max < p

/-- 5: the sets of participants that can sign. -/
def Threshold.Admits {G : Group} (T : Threshold G.p) (l : List G.NonZeroScalar) : Prop :=
  T.min ≤ l.length ∧ l.length ≤ T.max ∧ l.Nodup ∧ ∀ i ∈ l, i.val.val ≤ T.max

/-- 5: an identifier and a signing key. -/
structure Share (G : Group) where
  id : G.NonZeroScalar
  sk : G.Scalar

/-- 5: group info. -/
structure GroupInfo (G : Group) (max : Nat) where
  PK : G.Element
  keys : Vector G.Element max

/-- 5.1: the hiding and the binding nonce. -/
structure Nonces (G : Group) where
  (d e : G.Scalar)

def Suite.nonces (S : Suite) (sk : S.Scalar) (random₁ random₂ : RBG 32) : Except Error (Nonces S.toGroup) := do
  return ⟨← S.nonce sk random₁, ← S.nonce sk random₂⟩

def Nonces.commitment {G : Group} (n : Nonces G) (i : G.NonZeroScalar) : Commitment G :=
  ⟨i, base n.d, base n.e⟩

namespace Session
variable {S : Suite} (σ : Session S)

/-- 5.2: `zᵢ = dᵢ + ρᵢ eᵢ + c λᵢ sᵢ`. -/
def sign (me : Share S.toGroup) (n : Nonces S.toGroup) : Except Error S.Scalar := do
  return n.d + (← σ.factor me.id) * n.e + (← σ.weight me.id) * me.sk

/-- 5.2: a request as it arrives. -/
def receive (PK : S.Element) (msg : Bytes) (l : List (Bytes × Bytes × Bytes)) : Except Error (Session S) := do
  let l : List (Commitment S.toGroup) ← l.mapM fun (i, D, E) => do
    let i ← deserializeScalar i
    if h : i ≠ 0 then return ⟨⟨i, h⟩, ← deserializeElement D, ← deserializeElement E⟩ else throw .malformed
  if h : Ascending l then return ⟨PK, msg, l, h⟩ else throw .unsorted

/-- 5.2: round two of a participant who holds nonces or none. It gives the share, after which no nonces are held. -/
def respond (me : Share S.toGroup) (held : Option (Nonces S.toGroup)) :
    Except Error (Vector Byte S.Ns × Option (Nonces S.toGroup)) := do
  let n ← orError .notCommitted held
  let mine := n.commitment me.id
  if ∃ c ∈ σ.commitments, c.id = mine.id ∧ Same c.D mine.D ∧ Same c.E mine.E then
    return (serializeScalar (← σ.sign me n), none)
  else throw .notCommitted

/-- 5.3. -/
def aggregate (shares : List S.Scalar) : Except Error (S.Element × S.Scalar) := do return (← σ.R, shares.sum)

/-- 5.3: `zᵢ B - Dᵢ - ρᵢ Eᵢ - c λᵢ PKᵢ = I`. -/
def verifyShare (c : Commitment S.toGroup) (PKᵢ : S.Element) (z : S.Scalar) : Except Error Bool := do
  return Sum.Vanishes [(z, S.B), (-1, c.D), (-(← σ.factor c.id), c.E), (-(← σ.weight c.id), PKᵢ)]

/-- 5.4: the participants whose shares are invalid. -/
def culprits (replies : List (Commitment S.toGroup × S.Element × S.Scalar)) : Except Error (List S.NonZeroScalar) :=
  replies.filterMapM fun (c, PKᵢ, z) => do return if ← σ.verifyShare c PKᵢ z then none else some c.id

end Session

/-- A. -/
def encodeSignature {G : Group} (sig : G.Element × G.Scalar) : Except Error (Vector Byte (G.Ne + G.Ns)) := do
  return (← serializeElement sig.1) ++ serializeScalar sig.2

/-- 6: verification of an encoded signature. -/
def Suite.verify (S : Suite) (PK : Vector Byte S.Ne) (msg : Bytes) (sig : Vector Byte (S.Ne + S.Ns)) :
    Except Error Bool :=
  let R := first S.Ne sig.toList
  match S.point R, S.point PK, deserializeScalar (sig.toList.drop S.Ne) with
  | some R', some PK', .ok z => do
    let c ← S.challengeOf R PK msg
    return S.name (S.times S.cofactor (Sum.value [(z, S.B), (-1, R'), (-c, PK')])) = none
  | _, _, _ => pure false

/-- 5.3: what the Coordinator does with the shares that arrive. -/
def Session.publish {S : Suite} (σ : Session S) (shares : List Bytes) : Except Error (Vector Byte (S.Ne + S.Ns)) := do
  let sig ← encodeSignature (← σ.aggregate (← shares.mapM deserializeScalar))
  if ← S.verify (← serializeElement σ.PK) σ.msg sig then return sig else throw .invalidSignature

/-! ## 6 Ciphersuites -/

/-- 6: a hash function with its limit. -/
def within (H : Hash) (m : Bytes) : Option (Vector Byte H.L) := if h : m.length < H.max then some (H m h) else none

/-- 6.1, 6.3: the subgroup of order `p` of an Edwards curve, in extended coordinates. -/
abbrev edwards {q : Nat} [NeZero q] (E : Edwards (GF q)) (P : GF q × GF q) (p n : Nat) [NeZero p]
    (encode : GF q × GF q → Vector Byte n) (decode : Vector Byte n → Option (GF q × GF q))
    (fits : p ≤ 2 ^ (8 * n) := by decide +kernel) : Group where
  p := p
  Element := Extended (GF q)
  I := .ofAffine (0, 1)
  add := E.addExtended
  times := E.mulExtended
  B := .ofAffine P
  Ne := n
  Ns := n
  name A := if A.toAffine = (0, 1) then none else some (encode A.toAffine)
  named buf := ((decode buf).map .ofAffine).filter fun A =>
    A.toAffine ≠ (0, 1) ∧ (E.mulExtended p A).toAffine = (0, 1)
  endian := .little
  fits := fits

/-- 6.1 to 6.3: the digest of `separator u ++ m` as a little-endian number modulo `p`. -/
def reduced (p : Nat) [NeZero p] {n : Nat} (H : Bytes → Option (Vector Byte n)) (separator : Use → Bytes) (u : Use)
    (m : Bytes) : Option (GF p) :=
  (H (separator u ++ m)).map fun h : Vector Byte n => .ofNat p (natOfBytesLE h)

/-- 6.1, 6.2. -/
def order25519 : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

instance : NeZero order25519 := ⟨by decide +kernel⟩

/-- 6.1. -/
def Ed25519 : Suite :=
  let contextString := ascii "FROST-ED25519-SHA512-v1"
  { edwards edwards25519 edwards25519.P order25519 32 Rfc8032.Ed25519.encode Rfc8032.Ed25519.decode with
    contextString
    Nh := 64
    H := within Fips180.SHA512.bytes
    toScalar := reduced _ (within Fips180.SHA512.bytes) fun
      | .chal => []
      | u => contextString ++ u.label
    point buf := (Rfc8032.Ed25519.decode buf).map .ofAffine
    cofactor := 8 }

/-- 6.2. The identity is the element whose encoding is zero. -/
def ristretto255 : Suite :=
  let contextString := ascii "FROST-RISTRETTO255-SHA512-v1"
  let named (buf : Vector Byte 32) := if buf = .replicate 32 0 then none else Rfc9496.ristretto255.Decode buf
  { p := order25519
    Element := Extended F25519
    I := .ofAffine (0, 1)
    add := edwards25519.addExtended
    times := edwards25519.mulExtended
    B := .ofAffine edwards25519.P
    Ne := 32
    Ns := 32
    name A := (some (Rfc9496.ristretto255.Encode A)).filter (· ≠ .replicate 32 0)
    named
    endian := .little
    fits := by decide +kernel
    contextString
    Nh := 64
    H := within Fips180.SHA512.bytes
    toScalar := reduced _ (within Fips180.SHA512.bytes) (contextString ++ ·.label)
    point := named
    cofactor := 1 }

/-- 6.3. -/
def order448 : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

instance : NeZero order448 := ⟨by decide +kernel⟩

def Ed448 : Suite :=
  let contextString := ascii "FROST-ED448-SHAKE256-v1"
  let H (m : Bytes) := some (Rfc8032.SHAKE256 m 114)
  { edwards edwards448 edwards448.P order448 57 Rfc8032.Ed448.encode Rfc8032.Ed448.decode with
    contextString
    Nh := 114
    H
    toScalar := reduced _ H fun
      | .chal => ascii "SigEd448" ++ [0, 0]
      | u => contextString ++ u.label
    point buf := (Rfc8032.Ed448.decode buf).map .ofAffine
    cofactor := 4 }

/-- 6.4, 6.5: a curve of prime order over a field of 32 bytes, with SHA-256. -/
def weierstrass {q : Nat} [NeZero q] (D : Domain (.prime q)) (p : Nat) [NeZero p] (contextString : Bytes)
    (sizes : Sec1.mlen (.prime q) = 32 ∧ p ≤ 2 ^ (8 * 32) := by decide +kernel) : Suite :=
  let named (buf : Vector Byte 33) :=
    (Sec1.octetsToPoint D.toCurve buf).filter fun A => Sec1.partiallyValidatePublicKey D A.val
  { p
    Element := Point (.prime q)
    I := none
    add := D.add
    times := D.mul
    B := some D.G
    Ne := 33
    Ns := 32
    name A := A.map fun P => first 33 (Sec1.pointToOctets true (some P)) (by simp [Sec1.pointToOctets, sizes.1])
    named
    endian := .big
    fits := sizes.2
    contextString
    Nh := 32
    H := within Fips180.SHA256.bytes
    toScalar u m := (Rfc9380.expand_message_xmd Fips180.SHA256.bytes m (contextString ++ u.label) 48).map
      fun h : Vector Byte 48 => .ofNat p (natOfBytesBE h)
    point := named
    cofactor := 1 }

/-- 6.4. -/
def orderP256 : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

instance : NeZero orderP256 := ⟨by decide +kernel⟩

def P256 : Suite := weierstrass Sp800186.P256 orderP256 (ascii "FROST-P256-SHA256-v1")

/-- 6.5. -/
def orderSecp256k1 : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

instance : NeZero orderSecp256k1 := ⟨by decide +kernel⟩

def secp256k1 : Suite := weierstrass Sp800186.secp256k1 orderSecp256k1 (ascii "FROST-secp256k1-SHA256-v1")

/-! ## B Schnorr signatures in prime-order groups -/

/-- B. -/
def Suite.schnorrSign (S : Suite) (msg : Bytes) (sk : S.Scalar) (random : Option S.Scalar) :
    Except Error (S.Element × S.Scalar) := do
  let r ← orError .noRandomness random
  return (base r, r + (← S.challenge (base r) (base sk) msg) * sk)

def Suite.schnorrVerify (S : Suite) (msg : Bytes) (sig : S.Element × S.Scalar) (PK : S.Element) :
    Except Error Bool := do
  return Sum.Vanishes [(sig.2, S.B), (-1, sig.1), (-(← S.challenge sig.1 PK msg), PK)]

/-! ## C Trusted dealer key generation -/

section
variable {G : Group} (T : Threshold G.p)

/-- C.1: the identifiers `1, …, MAX_PARTICIPANTS`. -/
def Threshold.identifier (i : Fin T.max) : G.NonZeroScalar :=
  have := T.bounds
  ⟨⟨i.val + 1, by omega⟩, fun e => Nat.succ_ne_zero _ ((congrArg GF.val e).trans (Nat.zero_mod _))⟩

/-- C.1: the polynomial with the constant term `s`. -/
def Threshold.polynomial (s : G.Scalar) (coefficients : Vector G.Scalar (T.min - 1)) : Vector G.Scalar T.min :=
  have := T.bounds
  (#v[s] ++ coefficients).cast (by omega)

def Threshold.shares (f : Vector G.Scalar T.min) : Vector (Share G) T.max :=
  .ofFn fun i => ⟨T.identifier i, evaluate f (T.identifier i)⟩

/-- C.1.1. -/
def interpolate {p : Nat} [NeZero p] (points : List (GF p × GF p)) : Except Error (GF p) :=
  List.sum <$> points.mapM fun (x, y) => do return y * (← lagrange (points.map (·.1)) x)

/-- C.1. -/
def Threshold.combine (points : List (G.Scalar × G.Scalar)) : Except Error G.Scalar :=
  if T.min ≤ points.length then interpolate points else throw .invalidParameters

/-- C.2: `f(x) B` from the commitments to the coefficients of `f`. -/
def inExponent (A : List G.Element) (x : G.Scalar) : G.Sum := A.zipIdx.map fun (Aⱼ, j) => (x ^ j, Aⱼ)

def vssCommit {n : Nat} (f : Vector G.Scalar n) : Vector G.Element n := f.map base

def vssVerify (share : Share G) (A : Vector G.Element T.min) : Bool :=
  Sum.Vanishes ((-share.sk, G.B) :: inExponent A share.id)

def Threshold.groupInfo (A : Vector G.Element T.min) : GroupInfo G T.max where
  PK := A[0]'T.bounds.1
  keys := .ofFn fun i => (inExponent A (T.identifier i)).value

/-- C: what the dealer hands out. -/
structure Dealing where
  shares : Vector (Share G) T.max
  PK : G.Element
  commitment : Vector G.Element T.min

def Threshold.deal (s : G.Scalar) (random : Vector (Option G.Scalar) (T.min - 1)) : Except Error (Dealing T) := do
  let f := T.polynomial s (← random.mapM (orError .noRandomness))
  return ⟨T.shares f, base s, vssCommit f⟩

end

/-! ## D Random scalar generation -/

namespace Group
variable (G : Group)

/-- D.1: what one draw decides, namely nothing, a failure or a scalar. -/
def attempt : RBG G.Ns → Option (Option G.Scalar)
  | none => some none
  | some buf => (deserializeScalar buf).toOption.map some

/-- D.1: draw `k` is the first that decides, and it gives `result`. -/
def Sampled (random : Nat → RBG G.Ns) (k : Nat) (result : Option G.Scalar) : Prop :=
  (∀ j < k, G.attempt (random j) = none) ∧ G.attempt (random k) = some result

/-- D.1: `|p - 2^b| < 2^(b/2)`, squared. -/
def Close (b : Nat) : Prop := ((G.p : Int) - 2 ^ b) ^ 2 < 2 ^ b

def withoutRejection {b : Nat} (random : BitVec b) : G.Scalar := .ofNat G.p random.toNat

/-- D.2. -/
def wideLen : Nat := ceilDiv (3 * Sec1.clog2 G.p) 16

def wide (endian : Endian) (random : RBG G.wideLen) : Option G.Scalar :=
  random.map fun buf : Vector Byte _ => .ofNat G.p (endian.number buf)

end Group

end Standards.Rfc9591Second
