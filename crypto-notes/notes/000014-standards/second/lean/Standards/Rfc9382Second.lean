import Standards.Rfc4493
import Standards.Rfc5869
import Standards.Rfc8032
import Standards.Sec1

/-!
# RFC 9382, SPAKE2, a Password-Authenticated Key Exchange (September 2023), second text

The group is a type with the notation of an additive group, so that the same definitions run on coordinates and
speak of Mathlib's groups. What A and B do alike is one function of the role. A party is a process that sends and
receives messages.
-/
namespace Standards.Rfc9382Second
open Rfc8032 (ascii)

/-! ## 3 Definition of SPAKE2 -/

/-- 3.1: the roles. -/
inductive Role
  | A | B
  deriving DecidableEq

def Role.peer : Role → Role
  | A => B
  | B => A

/-- 3.1: what a party does next, with messages in `μ`, reasons to abort in `ε` and results in `α`. -/
inductive Process (μ ε α : Type)
  | complete (a : α)
  | abort (e : ε)
  | transmit (m : μ) (next : Process μ ε α)
  | receive (next : μ → Process μ ε α)

namespace Process
variable {μ ε α β : Type}

def andThen : Process μ ε α → (α → Process μ ε β) → Process μ ε β
  | complete a, f => f a
  | abort e, _ => abort e
  | transmit m next, f => transmit m (next.andThen f)
  | receive next, f => receive fun m => (next m).andThen f

instance : Monad (Process μ ε) := {pure := complete, bind := andThen}

def send (m : μ) : Process μ ε Unit := transmit m (complete ())
def expect : Process μ ε μ := receive complete
def orAbort (x : Option α) (e : ε) : Process μ ε α := x.elim (abort e) complete
def require (c : Prop) [Decidable c] (e : ε) : Process μ ε Unit := if c then complete () else abort e

/-- 3.1: the messages that a party sends when these arrive, and its result unless it waits for more. -/
def run : Process μ ε α → List μ → List μ × Option (Except ε α)
  | complete a, _ => ([], some (.ok a))
  | abort e, _ => ([], some (.error e))
  | transmit m next, arriving => (next.run arriving).map (m :: ·) id
  | receive _, [] => ([], none)
  | receive next, m :: arriving => (next m).run arriving

end Process
open Process

/-- 3.2: the order `p * h`, the generator, and the representation of elements. -/
structure Setting (G : Type) where
  (p h : Nat)
  P : G
  encode : G → Bytes
  decode : Bytes → Option G
  [nonzero : NeZero p]

attribute [instance] Setting.nonzero

/-- 3.2: `Hash` with `n` bytes of output, `KDF`, and `MAC` with keys of `k` bytes, each on its domain. -/
structure Primitives (n k : Nat) where
  Hash : Bytes → Option (Vector Byte n)
  KDF : (ikm salt info : Bytes) → (L : Nat) → Option (Vector Byte L)
  MAC : Vector Byte k → Bytes → Option Bytes

/-- 3.2: the digit of `256 ^ i` in `x`, and `len(S)`. -/
def digit (x i : Nat) : Byte := .ofNat 8 (x / 256 ^ i)

def len (S : Bytes) : Vector Byte 8 := .ofFn fun i => digit S.length i

/-- 3.2: `len(S₁) || S₁ || len(S₂) || S₂ || …`, if eight bytes hold each length. -/
def framed (S : List Bytes) : Option Bytes :=
  if ∀ s ∈ S, s.length < 256 ^ 8 then some (S.flatMap fun s => (len s).toList ++ s) else none

/-- 3.2: the two halves of a string. -/
def halves {n : Nat} (X : Vector Byte (n + n)) : Role → Vector Byte n
  | .A => .ofFn fun i => X[i.val]
  | .B => .ofFn fun i => X[n + i.val]

abbrev AAD := {s : Bytes // 8 * s.length ≤ 2 ^ 16 - 128}

/-- 3.2: the letter of the element that a role uses, and that element on another curve. -/
def Role.letter : Role → Bytes
  | A => ascii "M"
  | B => ascii "N"

variable {G : Type}

def otherCurve (hash_to_curve : Bytes → Option G) (x : Bytes) (r : Role) : Option G :=
  hash_to_curve (r.letter ++ ascii " SPAKE2 seed OID " ++ x)

/-- 3.2: `w` from the output of `MHF`. -/
def Setting.w (S : Setting G) (output : Bytes) : Fin S.p := .ofNat S.p (natOfBytesBE output)

/-- 3.2: what A and B are provisioned with. `element` gives `M` and `N`. -/
structure Shared (S : Setting G) where
  element : Role → G
  identity : Role → Bytes
  aad : AAD
  w : Fin S.p

/-- 3.3: a scalar in as many bytes as `p` has digits. -/
def Setting.scalar (S : Setting G) (w : Fin S.p) : Vector Byte (S.p.log2 / 8 + 1) :=
  .ofFn fun i => digit w i.rev

/-- 3.3: why a party aborts. -/
inductive Abort
  | element | confirmation | domain
  deriving DecidableEq

namespace Shared
variable [Add G] [Sub G] [SMul Nat G] {S : Setting G} (s : Shared S) {n k : Nat} (F : Primitives (n + n) k)

/-- 3.3: `pA` and `pB`, from `x` and `y`. -/
def share (r : Role) (x : Fin S.p) : G := s.w.val • s.element r + x.val • S.P

/-- 3.3: `K`, from the share of the peer. -/
def K (r : Role) (x : Fin S.p) (received : G) : G := x.val • S.h • (received - s.w.val • s.element r.peer)

/-- 3.3. -/
def TT (share : Role → G) (K : G) : Option Bytes :=
  framed [s.identity .A, s.identity .B, S.encode (share .A), S.encode (share .B), S.encode K, S.scalar s.w]

/-! ## 4 Key schedule and key confirmation -/

/-- 4: `Ke`, and `KcA` and `KcB`. -/
def keys (TT : Bytes) : Option (Vector Byte n × (Role → Vector Byte k)) := do
  let digest ← F.Hash TT
  let Kc ← F.KDF (halves digest .B) [] (ascii "ConfirmationKeys" ++ s.aad) (k + k)
  return (halves digest .A, halves Kc)

/-- 4: `Ke`, the confirmation that `r` sends and the one that it expects. -/
def secrets (r : Role) (x : Fin S.p) (received : G) : Option (Vector Byte n × Bytes × Bytes) := do
  let TT ← s.TT (fun q => if q = r then s.share r x else received) (s.K r x received)
  let (Ke, Kc) ← s.keys F TT
  return (Ke, ← F.MAC (Kc r) TT, ← F.MAC (Kc r.peer) TT)

/-- 3.1: the two columns of the figure. -/
def party : Role → Fin S.p → Process Bytes Abort (Vector Byte n)
  | .A, x => do
    send (S.encode (s.share .A x))
    let pB ← orAbort (S.decode (← expect)) .element
    let (Ke, cA, cB) ← orAbort (s.secrets F .A x pB) .domain
    send cA
    require ((← expect) = cB) .confirmation
    return Ke
  | .B, y => do
    let pA ← orAbort (S.decode (← expect)) .element
    send (S.encode (s.share .B y))
    let (Ke, cB, cA) ← orAbort (s.secrets F .B y pA) .domain
    require ((← expect) = cA) .confirmation
    send cB
    return Ke

end Shared

/-! ## 5 Per-user M and N, and M = N -/

section
variable (hash_to_curve : Bytes → Option G) {n k : Nat} (F : Primitives n k)

/-- 5. -/
def perUser (identity : Role → Bytes) (r : Role) : Option G := do
  hash_to_curve (← F.Hash (r.letter ++ ascii " SPAKE2" ++ (← framed [identity .A, identity .B])))

def symmetric (_ : Role) : Option G := do hash_to_curve (← F.Hash (ascii "M AND N SPAKE2"))

end

/-! ## 6 Ciphersuites -/

/-- 6: coordinates on the two forms of curve, with the operations of the group. -/
def Affine {K : Fq} (_ : Curve K) := Point K

section
variable {K : Fq} {E : Curve K}
instance : Zero (Affine E) := ⟨none⟩
instance : Add (Affine E) := ⟨E.add⟩
instance : Neg (Affine E) := ⟨Curve.neg⟩
instance : Sub (Affine E) := ⟨E.sub⟩
instance : SMul Nat (Affine E) := ⟨E.mul⟩
instance : DecidableEq (Affine E) := inferInstanceAs (DecidableEq (Option _))
end

def Twisted {p : Nat} (_ : Edwards (GF p)) := GF p × GF p

section
variable {p : Nat} [NeZero p] {E : Edwards (GF p)}
instance : Zero (Twisted E) := ⟨(0, 1)⟩
instance : Add (Twisted E) := ⟨E.add⟩
instance : Sub (Twisted E) := ⟨fun X Y => E.add X (Edwards.neg Y)⟩
instance : SMul Nat (Twisted E) := ⟨fun k X => (E.mulExtended k (.ofAffine X)).toAffine⟩
instance : DecidableEq (Twisted E) := inferInstanceAs (DecidableEq (_ × _))
end

/-- 6: a decoding of `n` bytes, which refuses other lengths. -/
def ofLength (n : Nat) (decode : Vector Byte n → Option G) (X : Bytes) : Option G :=
  if h : X.length = n then decode (first n X) else none

/-- 6: the uncompressed encoding of SEC 1, and the encodings of RFC 8032. -/
def sec1 {K : Fq} (D : Domain K) : Setting (Affine D.toCurve) where
  p := D.n
  h := D.h
  P := some D.G
  encode := Sec1.pointToOctets false
  decode X := (Sec1.octetsToPoint D.toCurve X).filter fun Y => Sec1.pointToOctets false Y = X

open Rfc7748 Rfc8032 in
def ed25519 : Setting (Twisted edwards25519) :=
  ⟨Ed25519.L, edwards25519.cofactor, Ed25519.B, (Ed25519.encode ·), ofLength 32 Ed25519.decode⟩

open Rfc7748 Rfc8032 in
def ed448 : Setting (Twisted edwards448) :=
  ⟨Ed448.L, edwards448.cofactor, Ed448.B, (Ed448.encode ·), ofLength 57 Ed448.decode⟩

/-- Table 1: the columns. -/
inductive Group
  | P256 | P384 | P521 | edwards25519 | edwards448

inductive SHA
  | SHA256 | SHA512

inductive MAC
  | HMAC | CMAC

namespace Group

@[reducible] def Element : Group → Type
  | P256 => Affine Sp800186.P256.toCurve
  | P384 => Affine Sp800186.P384.toCurve
  | P521 => Affine Sp800186.P521.toCurve
  | edwards25519 => Twisted Rfc7748.edwards25519
  | edwards448 => Twisted Rfc7748.edwards448

variable {g : Group}
instance : Zero g.Element := match g with | P256 | P384 | P521 | edwards25519 | edwards448 => inferInstance
instance : Add g.Element := match g with | P256 | P384 | P521 | edwards25519 | edwards448 => inferInstance
instance : Sub g.Element := match g with | P256 | P384 | P521 | edwards25519 | edwards448 => inferInstance
instance : SMul Nat g.Element := match g with | P256 | P384 | P521 | edwards25519 | edwards448 => inferInstance
instance : DecidableEq g.Element := match g with | P256 | P384 | P521 | edwards25519 | edwards448 => inferInstance

def setting : (g : Group) → Setting g.Element
  | P256 => sec1 _
  | P384 => sec1 _
  | P521 => sec1 _
  | edwards25519 => ed25519
  | edwards448 => ed448

end Group

abbrev SHA.half : SHA → Nat
  | SHA256 => 16
  | SHA512 => 32

abbrev SHA.H : SHA → Hash
  | SHA256 => Fips180.SHA256.bytes
  | SHA512 => Fips180.SHA512.bytes

/-- Table 1: the functions on their domains. -/
def HKDF (H : Hash) (ikm salt info : Bytes) (L : Nat) : Option (Vector Byte L) :=
  if h : salt.length < H.max ∧ H.B + ikm.length < H.max ∧ L ≤ 255 * H.L ∧ H.B + H.L + info.length + 1 < H.max then
    some (Rfc5869.HKDF_Expand H (Rfc5869.HKDF_Extract H salt ikm) info L)
  else none

def HMAC (H : Hash) (key message : Bytes) : Option Bytes :=
  if h : _ then some (Rfc2104.HMAC H key message h) else none

/-- Table 1: the length of a key, where `k` is chosen for HMAC, and the three functions of a row. -/
abbrev MAC.key (k : Nat) : MAC → Nat
  | HMAC => k
  | CMAC => 16

def primitives (f : SHA) (m : MAC) (k : Nat) : Primitives (f.half + f.half) (m.key k) where
  Hash X := (Sec1.hash f.H X).map (·.cast (by cases f <;> rfl))
  KDF := HKDF f.H
  MAC := match m with
    | .HMAC => (HMAC f.H ·)
    | .CMAC => fun key message => some (Rfc4493.AES_CMAC key (Sec1.whole message))

def table1 : List (Group × SHA × MAC) := [
  (.P256, .SHA256, .HMAC), (.P256, .SHA512, .HMAC), (.P384, .SHA256, .HMAC), (.P384, .SHA512, .HMAC),
  (.P521, .SHA512, .HMAC), (.edwards25519, .SHA256, .HMAC), (.edwards448, .SHA512, .HMAC),
  (.P256, .SHA256, .CMAC), (.P256, .SHA512, .CMAC)]

/-- Table 1: the functions of a ciphersuite. -/
abbrev suite (f : SHA) (m : MAC) := primitives f m f.half

namespace Group

/-- 6: the length of a compressed point, and the point. -/
abbrev size : Group → Nat
  | P256 => 33 | P384 => 49 | P521 => 67 | edwards25519 => 32 | edwards448 => 57

def decompress : (g : Group) → Vector Byte g.size → Option g.Element
  | P256, X => Sec1.octetsToPoint Sp800186.P256.toCurve X
  | P384, X => Sec1.octetsToPoint Sp800186.P384.toCurve X
  | P521, X => Sec1.octetsToPoint Sp800186.P521.toCurve X
  | edwards25519, X => Rfc8032.Ed25519.decode X
  | edwards448, X => Rfc8032.Ed448.decode X

/-- 6: the strings printed for `M` and `N`, their seeds, and the points. -/
def printed : (g : Group) → Role → BitVec (8 * g.size)
  | P256, .A => 0x02886e2f97ace46e55ba9dd7242579f2993b64e16ef3dcab95afd497333d8fa12f
  | P256, .B => 0x03d8bbd6c639c62937b04d997f38c3770719c629d7014d49a24b4f98baa1292b49
  | P384, .A => 0x030ff0895ae5ebf6187080a82d82b42e2765e3b2f8749c7e05eba366434b363d3dc_36f15314739074d2eb8613fceec2853
  | P384, .B => 0x02c72cf2e390853a1c1c4ad816a62fd15824f56078918f43f922ca21518f9c543bb_252c5490214cf9aa3f0baab4b665c10
  | P521, .A => 0x02003f06f38131b2ba2600791e82488e8d20ab889af753a41806c5db18d37d85608 * 16 ^ 67 +
      0xcfae06b82e4a72cd744c719193562a653ea1f119eef9356907edc9b56979962d7aa
  | P521, .B => 0x0200c7924b9ec017f3094562894336a53c50167ba8c5963876880542bc669e494b25 * 16 ^ 66 +
      0x32d76c5b53dfb349fdf69154b9e0048c58a42e8ed04cef052a3bc349d95575cd25
  | edwards25519, .A => 0xd048032c6ea0b6d697ddc2e86bda85a33adac920f1bf18e1b0c6d166a5cecdaf
  | edwards25519, .B => 0xd3bfb518f44f3430f29d0c92af503865a1ed3281dc69b35dd868ba85f886c4ab
  | edwards448, .A => 0xb6221038a775ecd007a4e4dde39fd76ae91d3cf0cc92be8f0c2fa6d6b66f9a12 * 16 ^ 50 +
      0x942f5a92646109152292464f3e63d354701c7848d9fc3b8880
  | edwards448, .B => 0x6034c65b66e4cd7a49b0edec3e3c9ccc4588afd8cf324e29f0a84a072531c4db * 16 ^ 50 +
      0xf97ff9af195ed714a689251f08f8e06e2d1f24a0ffc0146600

def name : Group → String
  | P256 => "1.2.840.10045.3.1.7"
  | P384 => "1.3.132.0.34"
  | P521 => "1.3.132.0.35"
  | edwards25519 => "edwards25519"
  | edwards448 => "edwards448"

def seed (g : Group) (r : Role) : Bytes := ascii g.name ++ ascii " point generation seed (" ++ r.letter ++ ascii ")"

def element (g : Group) (r : Role) : g.Element :=
  (g.decompress (bytesBE (g.printed r))).get (by cases g <;> cases r <;> decide +kernel)

end Group

/-! ## A Algorithm used for point generation -/

/-- A: the first value of `f i, f (i + 1), …`. -/
def firstValue {α : Type} (f : Nat → Option α) (i : Nat := 0) : IfEnds α :=
  match f i with
  | some a => some a
  | none => firstValue f (i + 1)
partial_fixpoint

/-- A: the block that follows `i` others. -/
def hashBlock (seed : Bytes) (h : seed.length < 2 ^ 61) (i : Nat) : Vector Byte 32 :=
  i.repeat (fun X => Fips180.SHA256.bytes X) (Fips180.SHA256.bytes seed h)

namespace Group
variable (g : Group)

/-- A: what becomes of the byte `b` in place `j`. -/
def format : Group → (j : Nat) → (b : Byte) → Byte
  | edwards25519, _, b => b
  | edwards448, j, b => if j = 56 then .ofNat 8 (b.toNat / 128 * 128) else b
  | _, j, b => if j = 0 then .ofNat 8 (2 + b.toNat % 2) else b

/-- A: the string after `i` blocks have been discarded. -/
def candidate (seed : Bytes) (h : seed.length < 2 ^ 61) (i : Nat) : Vector Byte g.size :=
  let blocks := Vector.ofFn fun j : Fin (ceilDiv g.size 32) => hashBlock seed h (i + j)
  (first g.size blocks.flatten (by simpa using le_ceilDiv_mul ..)).mapIdx g.format

/-- A: the string represents an element of order `p`. -/
def suitable (X : Vector Byte g.size) : Bool := (g.decompress X).any fun Y => Y ≠ 0 ∧ g.setting.p • Y = 0

def generate (seed : Bytes) (h : seed.length < 2 ^ 61 := by bound) : IfEnds (Vector Byte g.size) :=
  firstValue fun i => (some (g.candidate seed h i)).filter g.suitable

end Group
end Standards.Rfc9382Second
