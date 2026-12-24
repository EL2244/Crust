import Standards.Rfc6979
import Standards.Rfc9380
import Standards.Sec1

/-!
# RFC 9381, Verifiable Random Functions (August 2023), second text

This text reads the RSA-FDH-VRF as an `e`-th root modulo `n`, and the ECVRF as a proof that two discrete logarithms are
equal, whose challenge is a hash. The ECVRF is written for any type with `0`, `-` and `•`, so that it applies to
coordinates, on which it runs, and to a group.
-/
namespace Standards.Rfc9381Second

/-! ## 2, 3 VRFs and their properties -/

/-- 2: why there is no result. A verifier reports each as "INVALID". -/
inductive Refusal
  | tooLong | noPoint | length | range | point | key | weakKey | mismatch
  deriving DecidableEq

abbrev Result := Except Refusal

/-- 2: a value, or the reason for its absence. -/
def orElse {α : Type} (e : Refusal) : Option α → Result α
  | some a => .ok a
  | none => .error e

/-- 2: a condition, whose proof is the result. -/
def require (p : Prop) [Decidable p] (e : Refusal) : Result (PLift p) := if h : p then .ok ⟨h⟩ else .error e

/-- 2: `check` tells whether a proof is valid. -/
structure VRF where
  (SK PK : Type)
  hLen : Nat
  publicKey : SK → PK
  prove : SK → (alpha : Bytes) → IfEnds (Result Bytes)
  proofToHash : (pi : Bytes) → Result (Vector Byte hLen)
  check : PK → (alpha pi : Bytes) → Result Unit

namespace VRF
variable (V : VRF)

/-- 2: `VRF_hash`. -/
def hash (SK : V.SK) (alpha : Bytes) : IfEnds (Result (Vector Byte V.hLen)) :=
  (V.prove SK alpha).map (· >>= V.proofToHash)

/-- 2: `VRF_verify`. -/
def verify (PK : V.PK) (alpha pi : Bytes) : Result (Vector Byte V.hLen) := do
  V.check PK alpha pi
  V.proofToHash pi

/-- 3.1: some proof shows that `beta` is the output for `alpha`. -/
def Provable (PK : V.PK) (alpha : Bytes) (beta : Vector Byte V.hLen) : Prop := ∃ pi, V.verify PK alpha pi = .ok beta

/-- 3.1: what an adversary against uniqueness looks for. -/
def Ambiguous (PK : V.PK) : Prop :=
  ∃ alpha beta₁ beta₂, beta₁ ≠ beta₂ ∧ V.Provable PK alpha beta₁ ∧ V.Provable PK alpha beta₂

/-- 3.2: what an adversary against collision resistance looks for. -/
def Collides (PK : V.PK) : Prop :=
  ∃ alpha₁ alpha₂ beta, alpha₁ ≠ alpha₂ ∧ V.Provable PK alpha₁ beta ∧ V.Provable PK alpha₂ beta

end VRF

/-! ## Numbers and strings -/

/-- 5: the strings of at most `max` octets. -/
abbrev Text (max : Nat) := {X : Bytes // X.length ≤ max}

/-- 5: the numbers that `len` octets hold. -/
abbrev Number (len : Nat) := Fin (256 ^ len)

/-- 5: the length in octets of a positive number: `qLen` for `q`, and `k` for `n` in 4. -/
def size (n : Nat) : Nat := n.log2 / 8 + 1

theorem lt_size (n : Nat) : n < 256 ^ size n :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (by
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by unfold size; omega))

/-- 5: a number below `n` fits where `n` fits. -/
def fit {n : Nat} (a : Fin n) : Number (size n) := ⟨a, Nat.lt_trans a.isLt (lt_size n)⟩

/-- 5.5: the two representations. -/
inductive Endian
  | big | little

namespace Endian
variable (o : Endian) {len : Nat}

/-- 5.5: octet `i` is the digit of `256 ^ place i`. -/
def place (i : Fin len) : Fin len :=
  match o with
  | big => i.rev
  | little => i

/-- 5.5: `int_to_string`. -/
def string (a : Number len) : Vector Byte len :=
  .ofFn fun i => .ofFin ((a.val / 256 ^ (o.place i).val : Nat) mod 2 ^ 8)

/-- 5.5: `string_to_int`. -/
def number (X : Vector Byte len) : Number len :=
  have : NeZero (256 ^ len) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
  (((List.finRange len).map fun i => X[i].toNat * 256 ^ (o.place i).val).sum : Nat) mod 256 ^ len

end Endian

/-! ## 4 RSA-FDH-VRF -/

namespace RSA
open Rfc8017

/-- 4: a modulus of fewer than `2^32` octets. -/
abbrev Modulus := {n : Nat // size n < 2 ^ 32}

abbrev Public := {P : PublicKey // size P.n < 2 ^ 32}

/-- 4: a private key, with the public key that belongs to it. -/
structure Pair where
  K : PrivateKey
  P : Public

def Public.n (P : Public) : Modulus := ⟨P.val.n, P.2⟩

/-- 4: the fixed options. A salt that comes as an input is a constant function. -/
structure Suite where
  id : Bytes
  Hash : Hash
  salt : Modulus → Bytes

variable (S : Suite)

/-- 4.1: the full domain hash `EM`, one octet shorter than the modulus. -/
def Suite.EM (n : Modulus) (alpha : Bytes) : Result (Vector Byte (size n - 1)) :=
  orElse .tooLong (MGF1 S.Hash (S.id ++ [0x01] ++ S.salt n ++ alpha) _)

/-- 4.1: the root of the hash, in `k` octets. -/
def Suite.prove (key : Pair) (alpha : Bytes) : Result (Vector Byte (size key.P.n)) := do
  let EM ← S.EM key.P.n alpha
  let s ← orElse .range (RSASP1 key.K (Endian.big.number EM))
  let ⟨_⟩ ← require (s < 256 ^ size key.P.n) .range
  return Endian.big.string ⟨s, ‹_›⟩

/-- 4.2. -/
def Suite.proofToHash (pi : Bytes) : Result (Vector Byte S.Hash.L) := do
  let input := S.id ++ [0x02] ++ pi
  let ⟨short⟩ ← require (input.length < S.Hash.max) .tooLong
  return S.Hash input short

/-- 4.3: the proof is a residue modulo `n` in `k` octets, and its `e`-th power is the hash. -/
def Suite.check (P : Public) (alpha pi : Bytes) : Result Unit := do
  let ⟨_⟩ ← require (pi.length = size P.n) .length
  let s := Endian.big.number (first (size P.n) pi)
  let _ ← require (s < P.val.n.val) .range
  let EM ← S.EM P.n alpha
  let _ ← require (powMod s P.val.e P.val.n = Endian.big.number EM) .mismatch

/-- 4. -/
abbrev Suite.vrf : VRF where
  SK := Pair
  PK := Public
  hLen := S.Hash.L
  publicKey := Pair.P
  prove key alpha := some ((S.prove key alpha).map Vector.toList)
  proofToHash := S.proofToHash
  check := S.check

/-- 4.4: `MGF_salt`. -/
def salt (n : Modulus) : Vector Byte (4 + size n) :=
  Endian.big.string (len := 4) ⟨size n, n.2⟩ ++ Endian.big.string ⟨n, lt_size n⟩

/-- 4.4. -/
abbrev SHA256 : Suite := ⟨[0x01], Fips180.SHA256.bytes, (salt ·)⟩
abbrev SHA384 : Suite := ⟨[0x02], Fips180.SHA384.bytes, (salt ·)⟩
abbrev SHA512 : Suite := ⟨[0x03], Fips180.SHA512.bytes, (salt ·)⟩

end RSA

/-! ## 5 ECVRF -/

namespace EC

/-- 5: the options that are numbers, points, conversions or the hash function. `E` is the type of the points. -/
structure Options (E : Type) where
  id : Bytes
  (fLen ptLen q cLen cofactor : Nat)
  [nonzero : NeZero q]
  B : E
  Hash : Hash
  endian : Endian
  encode : E → Text ptLen
  decode : Bytes → Option E
  sizes : cLen ≤ Hash.L ∧ id.length + 5 * ptLen + 2 < Hash.max

attribute [instance] Options.nonzero

/-- 7.8: the uses of the hash function that the second octet tells apart. -/
inductive Use
  | encodeToCurve | challenge | proofToHash

def Use.front : Use → Byte
  | encodeToCurve => 0x01
  | challenge => 0x02
  | proofToHash => 0x03

/-- 5.1: the claim that one scalar takes `B` to `Y` and `H` to `Gamma`. -/
structure Claim (E : Type) where
  (Y H Gamma : E)

section
variable {E : Type} [Zero E] [Sub E] [SMul Nat E] [DecidableEq E]

namespace Options
variable (O : Options E)

/-- 7.8: the input of the hash function, and its value. -/
def frame (u : Use) (body : Bytes) : Bytes := O.id ++ [u.front] ++ body ++ [0x00]

def oracle (u : Use) (body : Bytes) (h : O.id.length + body.length + 2 < O.Hash.max := by bound) :
    Vector Byte O.Hash.L :=
  O.Hash (O.frame u body) (by simp [frame]; omega)

/-- 5.4.3: the challenge for a claim and the two points `U`, `V`. -/
def challenge (X : Claim E) (U V : E) : Number O.cLen :=
  have := O.sizes
  have (P : E) := (O.encode P).2
  O.endian.number (first O.cLen (O.oracle .challenge
    (O.encode X.Y ++ O.encode X.H ++ O.encode X.Gamma ++ O.encode U ++ O.encode V) (by grind)).toList)

/-- 5.4.4: a proof in its parts. -/
structure Proof where
  Gamma : E
  c : Number O.cLen
  s : Fin O.q

/-- 5.1: the proof for the scalar `x`, the hashed input `H` and the nonce `k`. -/
def respond (x : Nat) (H : E) (k : Fin O.q) : O.Proof :=
  let c := O.challenge ⟨x • O.B, H, x • H⟩ (k.val • O.B) (k.val • H)
  ⟨x • H, c, (k.val + c.val * x) mod O.q⟩

/-- 5.1: `pi_string`. -/
def Proof.string {O : Options E} (D : O.Proof) : Bytes :=
  O.encode D.Gamma ++ O.endian.string D.c ++ O.endian.string (fit D.s)

/-- 5.4.4. -/
def decodeProof (pi : Bytes) : Result O.Proof := do
  let ⟨_⟩ ← require (pi.length = O.ptLen + O.cLen + size O.q) .length
  let Gamma ← orElse .point (O.decode (first O.ptLen pi))
  let s := O.endian.number (first (size O.q) (pi.drop (O.ptLen + O.cLen)))
  let ⟨below⟩ ← require (s < O.q) .range
  return ⟨Gamma, O.endian.number (first O.cLen (pi.drop O.ptLen)), ⟨s, below⟩⟩

/-- 5.2: the output that belongs to `Gamma`. -/
def output (Gamma : E) : Vector Byte O.Hash.L :=
  have := O.sizes
  have := (O.encode (O.cofactor • Gamma)).2
  O.oracle .proofToHash (O.encode (O.cofactor • Gamma))

/-- 5.2. -/
def proofToHash (pi : Bytes) : Result (Vector Byte O.Hash.L) := (O.decodeProof pi).map (O.output ·.Gamma)

/-- 5.3: the challenge is that of the points which `c` and `s` determine. -/
def Consistent (Y H : E) (D : O.Proof) : Prop :=
  D.c = O.challenge ⟨Y, H, D.Gamma⟩ (D.s.val • O.B - D.c.val • Y) (D.s.val • H - D.c.val • D.Gamma)

instance (Y H D) : Decidable (O.Consistent Y H D) := instDecidableEqFin ..

/-- 5.4.5: the keys that are invalid. -/
def Weak (Y : E) : Prop := O.cofactor • Y = 0

instance (Y) : Decidable (O.Weak Y) := inferInstanceAs (Decidable (_ = _))

/-- 5.4.1.1: the point that the counter `ctr` gives, if it gives one other than the identity. -/
def attempt (interpret : Vector Byte O.Hash.L → Option E) (salted : Bytes)
    (h : O.id.length + salted.length + 3 < O.Hash.max) (ctr : Fin 256) : Option E :=
  ((interpret (O.oracle .encodeToCurve (salted ++ O.endian.string (len := 1) ctr))).map (O.cofactor • ·)).filter (· ≠ 0)

/-- 5.4.1.1: the point of the first counter that gives one. -/
def tryAndIncrement (interpret : Vector Byte O.Hash.L → Option E) (salt alpha : Bytes)
    (_h : O.fLen ≤ O.Hash.L := by decide) : Result E := do
  let ⟨short⟩ ← require (O.id.length + (salt ++ alpha).length + 3 < O.Hash.max) .tooLong
  orElse .noPoint ((List.finRange 256).findSome? (O.attempt interpret (salt ++ alpha) short))

/-- 5.4.1.2: the domain separation tag. -/
def DST (ID : Bytes) : Bytes := [0x45, 0x43, 0x56, 0x52, 0x46, 0x5F] ++ ID ++ O.id

/-- 5.4.1.2. -/
def h2cSuite {p : Nat} [NeZero p] (T : Rfc9380.Suite (GF p) E) (salt alpha : Bytes) : Result E :=
  orElse .tooLong (T.encode (O.DST T.ID) (salt ++ alpha))

/-- 5.4.2.1: the first candidate of RFC 6979 in `[1, q - 1]`. -/
def nonce6979 (x : Rfc6979.Range O.q) (m : Text O.ptLen)
    (h : O.Hash.B + O.Hash.L + 1 + 2 * Rfc6979.rolen O.q < O.Hash.max) : IfEnds (Fin O.q) :=
  have := O.sizes
  have := m.2
  (Rfc6979.kOfHash O.Hash (fun _ => true) x (bitsOfBytesMsb (O.Hash m (by omega)))).map fun ⟨k, _⟩ => ⟨k, by omega⟩

/-- 5.4.2.2: the string that is reduced, and the nonce. -/
def kString (SK : Vector Byte 32) (m : Text O.ptLen) (h : 64 ≤ O.Hash.L) : Vector Byte O.Hash.L :=
  have := O.sizes
  have := O.Hash.sizes
  have := m.2
  let hashed := O.Hash SK (by simp; omega)
  O.Hash ((Vector.ofFn fun i : Fin 32 => hashed[32 + i.val]'(by omega)).toList ++ m) (by simp; omega)

def nonce8032 (SK : Vector Byte 32) (m : Text O.ptLen) (h : 64 ≤ O.Hash.L) : Fin O.q :=
  (O.endian.number (O.kString SK m h)).val mod O.q

end Options

/-- 5: the remaining options. A salt that comes as an input is a constant function. -/
structure Suite (E : Type) extends Options E where
  SK : Type
  scalar : SK → Nat
  salt : (PK : Bytes) → Bytes
  encodeToCurve : (salt alpha : Bytes) → Result E
  nonce : SK → Text ptLen → IfEnds (Fin q)

namespace Suite
variable (S : Suite E)

/-- 5: `PK_string`. -/
def publicKey (SK : S.SK) : Bytes := S.encode (S.scalar SK • S.B)

/-- 5.1. -/
def prove (SK : S.SK) (alpha : Bytes) : IfEnds (Result S.Proof) :=
  match S.encodeToCurve (S.salt (S.publicKey SK)) alpha with
  | .error e => some (.error e)
  | .ok H => (S.nonce SK (S.encode H)).map fun k => .ok (S.respond (S.scalar SK) H k)

/-- 5.3: the steps that depend on the key alone. -/
def readKey (validate : Bool) (PK : Bytes) : Result E := do
  let Y ← orElse .key (S.decode PK)
  let _ ← require (validate → ¬S.Weak Y) .weakKey
  return Y

/-- 5.3. -/
def check (validate : Bool) (PK alpha pi : Bytes) : Result Unit := do
  let Y ← S.readKey validate PK
  let D ← S.decodeProof pi
  let H ← S.encodeToCurve (S.salt PK) alpha
  let _ ← require (S.Consistent Y H D) .mismatch

/-- 5. -/
abbrev vrf (validate : Bool) : VRF where
  SK := S.SK
  PK := Bytes
  hLen := S.Hash.L
  publicKey := S.publicKey
  prove SK alpha := (S.prove SK alpha).map (·.map (·.string))
  proofToHash := S.proofToHash
  check := S.check validate

end Suite
end

/-! ## 5.5 Ciphersuites -/

namespace P256
open Sp800186 (P256)

/-- 5.5: coordinates, with the operations of the curve. -/
def E := Point (.prime Sp800186.P256.p)

instance : Zero E := ⟨none⟩
instance : Sub E := ⟨P256.sub⟩
instance : SMul Nat E := ⟨P256.mul⟩
instance : DecidableEq E := inferInstanceAs (DecidableEq (Option _))

/-- 5.5. -/
abbrev options (id : Byte) : Options E where
  id := [id]
  fLen := 32
  ptLen := 33
  q := P256.n
  cLen := 16
  cofactor := 1
  B := some P256.G
  Hash := Fips180.SHA256.bytes
  endian := .big
  encode P := ⟨Sec1.pointToOctets true P, by
    have : Sec1.mlen (.prime Sp800186.P256.p) = 32 := by decide +kernel
    cases P <;> simp [Sec1.pointToOctets, this]⟩
  decode := Sec1.octetsToPoint P256.toCurve
  sizes := by simp

abbrev suite (id : Byte) (encodeToCurve : Bytes → Bytes → Result E) : Suite E where
  toOptions := options id
  SK := Sec1.Interval P256.n
  scalar := Subtype.val
  salt PK := PK
  encodeToCurve := encodeToCurve
  nonce x m := (options id).nonce6979 x m (by dsimp only; decide +kernel)

/-- 5.5: `interpret_hash_value_as_a_point`. -/
def interpret (s : Vector Byte 32) : Option E := Sec1.octetsToPoint P256.toCurve (0x02 :: s)

abbrev TAI := suite 0x01 ((options 0x01).tryAndIncrement interpret · ·)
abbrev SSWU := suite 0x02 ((options 0x02).h2cSuite Rfc9380.P256_XMD_SHA256_SSWU_NU)

end P256

namespace Edwards25519
open Rfc7748 Rfc8032

/-- 5.5: coordinates, with the operations of the curve. -/
def E := F25519 × F25519

instance : Zero E := ⟨(0, 1)⟩
instance : Sub E := ⟨fun P Q => edwards25519.add P (Edwards.neg Q)⟩
instance : SMul Nat E := ⟨edwards25519.mul⟩
instance : DecidableEq E := inferInstanceAs (DecidableEq (_ × _))

/-- 5.5: `string_to_point`. -/
def decode (s : Bytes) : Option E := if h : s.length = 32 then Ed25519.decode (first 32 s) else none

/-- 5.5. -/
abbrev options (id : Byte) : Options E where
  id := [id]
  fLen := 32
  ptLen := 32
  q := Ed25519.L
  cLen := 16
  cofactor := 8
  B := Ed25519.B
  Hash := Fips180.SHA512.bytes
  endian := .little
  encode P := ⟨Ed25519.encode P, by simp⟩
  decode := decode
  sizes := by simp

abbrev suite (id : Byte) (encodeToCurve : Bytes → Bytes → Result E) : Suite E where
  toOptions := options id
  SK := Vector Byte 32
  scalar := Ed25519.secretScalar
  salt PK := PK
  encodeToCurve := encodeToCurve
  nonce SK m := some ((options id).nonce8032 SK m (Nat.le_refl 64))

/-- 5.5: `interpret_hash_value_as_a_point`. -/
def interpret (s : Vector Byte 64) : Option E := decode (first 32 s.toList)

abbrev TAI := suite 0x03 ((options 0x03).tryAndIncrement interpret · ·)
abbrev ELL2 := suite 0x04 ((options 0x04).h2cSuite Rfc9380.edwards25519_XMD_SHA512_ELL2_NU)

/-- 5.4.5. -/
def bad_y2 : Nat := 2707385501144840649318225287225658788936804267575313519463743609750303402022

/-- 5.4.5: the other algorithm. The string without its last bit is one of seven numbers. -/
def Listed (y : Vector Byte 32) : Prop :=
  (Endian.little.number y).val % 2 ^ 255 ∈ [0, 1, bad_y2, p25519 - bad_y2, p25519 - 1, p25519, p25519 + 1]

end Edwards25519
end EC
end Standards.Rfc9381Second
