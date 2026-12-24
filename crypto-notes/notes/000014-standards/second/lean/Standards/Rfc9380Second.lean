import Standards.Fips180.Fast
import Standards.Fips202.Fast
import Standards.Rfc2104
import Standards.Rfc8032
import Standards.Rfc9496

/-!
# RFC 9380, Hashing to Elliptic Curves (August 2023), second text

Each procedure is given by the formulas that it computes, without its temporary variables. A suite is a record of
the parameters of section 8. `Theorems.Rfc9380Second` states the same clauses as relations in Mathlib's fields,
polynomials and groups, and shows that these functions satisfy them. In `F`, `x / 0 = 0`.
-/
namespace Standards.Rfc9380Second
open Rfc8032 (ascii)

/-! ## 2 Background -/

/-- 2.1: `F = GF(p^m)` with a basis over `GF(p)`. `entry x 0` is `x_1`. -/
class Entries (F : Type) where
  (p m : Nat)
  [nonzero : NeZero p]
  entry : F → Fin m → GF p
  element : (Fin m → GF p) → F

attribute [instance] Entries.nonzero
open Entries

/-- Table 1. -/
def q (F : Type) [Entries F] : Nat := p F ^ m F

instance {p : Nat} [NeZero p] : Entries (GF p) := { p, m := 1, entry x _ := x, element e := e 0 }

/-- 2.1: the element `a + b * I` of `GF(p^2)`, where `I^2 = n`. -/
structure Quadratic {p : Nat} (n : GF p) where
  (a b : GF p)
  deriving DecidableEq

namespace Quadratic
variable {p : Nat} [NeZero p] {n : GF p}

def I : Quadratic n := ⟨0, 1⟩
def norm (x : Quadratic n) : GF p := x.a ^ 2 - n * x.b ^ 2

instance {k : Nat} : OfNat (Quadratic n) k := ⟨⟨.ofNat p k, 0⟩⟩
instance : Add (Quadratic n) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub (Quadratic n) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg (Quadratic n) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul (Quadratic n) := ⟨fun x y => ⟨x.a * y.a + n * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : Pow (Quadratic n) Nat := ⟨iterate (· * ·) 1⟩
instance : Inv (Quadratic n) := ⟨fun x => let r := x.norm⁻¹; ⟨x.a * r, -x.b * r⟩⟩
instance : Div (Quadratic n) := ⟨fun x y => x * y⁻¹⟩
instance : Entries (Quadratic n) := { p, m := 2, entry x i := if i = 0 then x.a else x.b, element e := ⟨e 0, e 1⟩ }

end Quadratic

variable {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F Nat] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3] [OfNat F 4] [Entries F]

/-- 2.1: the three forms of curve, with the names of 6.6, 6.7 and 6.8. -/
inductive Curve (F : Type)
  | weierstrass (A B : F)
  | montgomery (J K : F)
  | edwards (a d : F)

namespace Curve

/-- 2.1: on the first two forms the identity has no coordinates. -/
@[reducible] def Point : Curve F → Type
  | weierstrass .. | montgomery .. => Option (F × F)
  | edwards .. => F × F

def add : (E : Curve F) → E.Point → E.Point → E.Point
  | weierstrass A B => Weierstrass.add ⟨A, B⟩
  | montgomery J K => Montgomery.add ⟨J, K⟩
  | edwards a d => Edwards.add ⟨a, d⟩

def mul : (E : Curve F) → Nat → E.Point → E.Point
  | weierstrass A B => Weierstrass.mul ⟨A, B⟩
  | montgomery J K => Montgomery.mul ⟨J, K⟩
  | edwards a d => Edwards.mul ⟨a, d⟩

end Curve

/-! ## 3 Encoding byte strings to elliptic curves

The two encodings are `Suite.encode`, under section 8. -/

/-- 3: `encode_to_curve` or `hash_to_curve`. -/
inductive Encoding
  | nonuniform
  | uniform
  deriving DecidableEq

/-- 3: the number of field elements, each of which is mapped to the curve. -/
@[reducible] def Encoding.count : Encoding → Nat
  | nonuniform => 1
  | uniform => 2

/-- 3.1: a domain separation tag. -/
abbrev Tag := {DST : Bytes // DST ≠ []}

/-! ## 4 Utility functions -/

/-- 4: Euler's criterion. -/
def isSquare (x : F) : Bool := let e := x ^ ((q F - 1) / 2); e = 0 ∨ e = 1

def inv0 (x : F) : F := x ^ (q F - 2)

def substr (str : Bytes) (sbegin slen : Nat) (h : sbegin + slen ≤ str.length := by bound) : Vector Byte slen :=
  .ofFn fun t => str[sbegin + t.val]

/-- 4.1: the parity of the first entry that is not zero. -/
def sgn0 (x : F) : Bool := (((List.finRange (m F)).map (entry x)).find? (· ≠ 0)).any (·.val % 2 = 1)

def sgn0Prime {p : Nat} (x : GF p) : Bool := x.val % 2 = 1

def sgn0Quadratic {p : Nat} [NeZero p] {n : GF p} (x : Quadratic n) : Bool :=
  sgn0Prime (if x.a = 0 then x.b else x.a)

/-! ## 5 Hashing to a finite field -/

/-- 5.2, 5.3: why no output is given. The last is the limit of the hash function on its input. -/
inductive Abort
  | outputTooLong
  | tagTooLong
  | inputTooLong
  deriving DecidableEq

/-- 5: `ceil(log2(n))` for `n ≥ 2`, the length of `n - 1` in bits. -/
def ceilLog2 (n : Nat) : Nat := (n - 1).log2 + 1

/-- 5: `L`. -/
def elementLength (p k : Nat) : Nat := ceilDiv (ceilLog2 p + k) 8

/-- 5.3. -/
abbrev Expand := (msg DST : Bytes) → (len : Nat) → Except Abort (Vector Byte len)

/-- 5.2: `OS2IP(tv) mod p`, by Horner's rule in `GF(p)`. -/
def residue (p : Nat) [NeZero p] (tv : Bytes) : GF p := tv.foldl (fun e b => 256 * e + .ofNat p b.toNat) 0

theorem offset_le {c m L : Nat} (i : Fin c) (j : Fin m) : L * (j + i * m) + L ≤ c * m * L := by
  have := Nat.mul_le_mul_right m i.isLt
  rw [← Nat.mul_succ, Nat.mul_comm _ L]
  exact Nat.mul_le_mul_left _ (by have := j.isLt; rw [Nat.succ_mul] at *; omega)

/-- 5.2. -/
def hashToField (F : Type) [Entries F] (L : Nat) (expand : Expand) (DST msg : Bytes) (count : Nat) :
    Except Abort (Vector F count) :=
  (expand msg DST (count * m F * L)).map fun (bytes : Vector Byte _) => .ofFn fun i => element fun j =>
    residue (p F) (substr bytes (L * (j + i * m F)) L (by simpa using offset_le (L := L) i j))

/-- 5.3.1, 5.3.2: `DST_prime`. -/
def tagged (DST : Bytes) (h : DST.length < 2 ^ 8 := by bound) : Bytes := DST ++ [.ofNatLT DST.length h]

/-- 5.3.1, 5.3.2: `I2OSP(len_in_bytes, 2)`. -/
def twoBytes (len : Nat) (h : len < 2 ^ 16 := by bound) : Bytes :=
  [.ofNatLT (len / 256) (by omega), .ofNatLT (len % 256) (by omega)]

/-- 5.3.1: `msg_prime`. -/
def xmdInput (s : Nat) (msg DST : Bytes) (len : Nat) (h : len < 2 ^ 16 ∧ DST.length < 2 ^ 8 := by bound) : Bytes :=
  List.replicate s 0 ++ msg ++ twoBytes len ++ [0] ++ tagged DST

/-- 5.3.1: `b_(i + 1) || … || b_(i + n)`, where `b_j = next b_(j - 1) j`. -/
def chain {b : Nat} (next : Vector Byte b → Byte → Vector Byte b) :
    (n : Nat) → (i : Byte) → Vector Byte b → Vector Byte (n * b)
  | 0, _, _ => (#v[] : Vector Byte 0).cast (by omega)
  | n + 1, i, previous =>
    let block := next previous (i + 1)
    (block ++ chain next n (i + 1) block).cast (by rw [Nat.succ_mul]; omega)

/-- 5.3.1. The chain starts from zeros, so that `b_1` follows the rule for the later blocks. -/
def expandXmd (H : Hash) : Expand := fun msg DST len =>
  have := H.sizes
  have : NeZero H.L := ⟨by omega⟩
  if h₁ : len > min (255 * H.L) (2 ^ 16 - 1) then .error .outputTooLong
  else if h₂ : DST.length > 255 then .error .tagTooLong
  else if h₃ : H.B + msg.length + DST.length + 4 ≥ H.max then .error .inputTooLong
  else
    let b₀ := H (xmdInput H.B msg DST len) (by simp [xmdInput, twoBytes, tagged]; omega)
    let next (b : Vector Byte H.L) (i : Byte) :=
      H ((b₀ ^^^ b).toList ++ [i] ++ tagged DST) (by simp [tagged]; omega)
    .ok (first len (chain next (ceilDiv len H.L) 0 (.replicate H.L 0)) (by simpa using le_ceilDiv_mul ..))

/-- 5.3.2: `H(m, d)`. -/
abbrev Xof := Bytes → (d : Nat) → Vector Byte d

/-- 5.3.2: `msg_prime`. -/
def xofInput (msg DST : Bytes) (len : Nat) (h : len < 2 ^ 16 ∧ DST.length < 2 ^ 8 := by bound) : Bytes :=
  msg ++ twoBytes len ++ tagged DST

/-- 5.3.2. -/
def expandXof (H : Xof) : Expand := fun msg DST len =>
  if h₁ : len > 65535 then .error .outputTooLong
  else if h₂ : DST.length > 255 then .error .tagTooLong
  else .ok (H (xofInput msg DST len) len)

def SHAKE128 : Xof := fun M d => bytesOfBitsLsb (Fips202.SHAKE128 (bitsOfBytesLsb M) (8 * d))
def SHAKE256 : Xof := fun M d => bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb M) (8 * d))

/-- 5.3: a variant with its primitive, and the name of the primitive in a Suite ID. -/
inductive Expander
  | xmd (name : String) (H : Hash)
  | xof (name : String) (H : Xof)

/-- 5.3.3: the tag that is used in place of `DST`. -/
def Expander.short (k : Nat) (DST : Bytes) : Expander → Except Abort Bytes := fun X =>
  let long := ascii "H2C-OVERSIZE-DST-" ++ DST
  if DST.length ≤ 255 then .ok DST else match X with
    | xmd _ H => if h : long.length < H.max then .ok (H long h) else .error .inputTooLong
    | xof _ H => .ok (H long (ceilDiv (2 * k) 8))

/-- 5.3, for a tag of any length. -/
def Expander.expand (k : Nat) (X : Expander) : Expand := fun msg DST len =>
  (X.short k DST).bind fun DST => match X with
    | xmd _ H => expandXmd H msg DST len
    | xof _ H => expandXof H msg DST len

/-! ## 6 Deterministic mappings

`sqrt` is any function that gives a square root of each square. -/

/-- 6.4: `y` or `-y`, whichever has the sign `s`. -/
def signed (s : Bool) (y : F) : F := if sgn0 y = s then y else -y

/-- 6.6. -/
def g (A B x : F) : F := x ^ 3 + A * x + B

/-- 6.6.1: the four criteria, and all that is asked of `Z`. -/
def SvdwCriteria (A B Z : F) : Prop :=
  let h := -(3 * Z ^ 2 + 4 * A) / (4 * g A B Z)
  g A B Z ≠ 0 ∧ h ≠ 0 ∧ isSquare h ∧ (isSquare (g A B Z) ∨ isSquare (g A B (-Z / 2)))

def SvdwZ (A B Z : F) : Prop := Z ≠ 0 ∧ SvdwCriteria A B Z

/-- 6.6.1: `x1`, `x2` and `x3`, with `c = tv4`. -/
def svdwCandidates (A B Z c u : F) : F × F × F :=
  let t := u ^ 2 * g A B Z
  if (1 + t) * (1 - t) = 0 then (-Z / 2, -Z / 2, Z) else
    (-Z / 2 - u * c / (1 + t), -Z / 2 + u * c / (1 + t),
      Z - 4 * g A B Z / (3 * Z ^ 2 + 4 * A) * ((1 + t) / (1 - t)) ^ 2)

/-- 6.6.1. -/
def svdw (sqrt : F → F) (A B Z u : F) : F × F :=
  let (x₁, x₂, x₃) := svdwCandidates A B Z (signed false (sqrt (-g A B Z * (3 * Z ^ 2 + 4 * A)))) u
  let x := ([x₁, x₂].find? fun x => isSquare (g A B x)).elim x₃ id
  (x, signed (sgn0 u) (sqrt (g A B x)))

/-- 6.6.2: the criteria for `Z`. A cubic is irreducible if and only if it has no root. -/
def SswuZ (A B Z : F) : Prop :=
  ¬isSquare Z ∧ Z ≠ -1 ∧ (∀ x, g A B x ≠ Z) ∧ isSquare (g A B (B / (Z * A)))

/-- 6.6.2. -/
def sswu (sqrt : F → F) (A B Z u : F) : F × F :=
  let t := Z * u ^ 2
  let x₁ := if t * (t + 1) = 0 then B / (Z * A) else -B / A * (1 + 1 / (t * (t + 1)))
  let x := if isSquare (g A B x₁) then x₁ else t * x₁
  (x, signed (sgn0 u) (sqrt (g A B x)))

/-- 6.6.3, E: `x = x_num / x_den` and `y = y' * y_num / y_den`, by coefficients from the constant term up. -/
structure Isogeny (F : Type) where
  (xNum xDen yNum yDen : List F)

def evaluate (k : List F) (x : F) : F := k.foldr (fun c r => c + x * r) 0

/-- 6.6.3: `iso_map`. -/
def Isogeny.map (φ : Isogeny F) : Option (F × F) → Option (F × F)
  | none => none
  | some (x, y) =>
    if evaluate φ.xDen x * evaluate φ.yDen x = 0 then none
    else some (evaluate φ.xNum x / evaluate φ.xDen x, y * evaluate φ.yNum x / evaluate φ.yDen x)

/-- 6.7.1, with `s = x * K` throughout. The sign is that of `y = t / K`. -/
def elligator2 (sqrt : F → F) (J K Z u : F) : F × F :=
  let y2 (s : F) := (s ^ 3 + J * s ^ 2 + s) / K ^ 3
  let s₁ := if 1 + Z * u ^ 2 = 0 then -J else -J / (1 + Z * u ^ 2)
  let s := if isSquare (y2 s₁) then s₁ else -s₁ - J
  (s, K * signed (isSquare (y2 s₁)) (sqrt (y2 s)))

/-- 6.8.1: a rational map, as the numerators and denominators of `v` and `w` (G.1). -/
structure Ratios (F : Type) where
  (xn xd yn yd : F)

/-- 6.8.1, D.1: the point, or the identity where a denominator is zero. -/
def Ratios.edwards (R : Ratios F) : F × F := if R.xd * R.yd = 0 then (0, 1) else (R.xn / R.xd, R.yn / R.yd)

/-- 6.8.1: the birational map `(c * s / t, (s - 1) / (s + 1))`. D.1 has `c = 1`. -/
def birational (c : F) : F × F → Ratios F
  | (s, t) => ⟨c * s, t, s - 1, s + 1⟩

/-- 8.6: the 4-isogeny of RFC 7748, 4.2. -/
def fourIsogeny : F × F → Ratios F
  | (s, t) => ⟨4 * t * (s ^ 2 - 1), (s ^ 2 - 1) ^ 2 + 4 * t ^ 2,
      s * (4 * t ^ 2 - (s ^ 2 - 1) ^ 2), s * (s ^ 2 - 1) ^ 2 - 2 * t ^ 2 * (s ^ 2 + 1)⟩

/-- 6.2: the mappings of section 6, each with its parameters, by the curves to which they map. -/
inductive Mapping : Curve F → Type
  | svdw {A B} (Z : F) : Mapping (.weierstrass A B)
  | sswu {A B} (Z : F) : Mapping (.weierstrass A B)
  | sswuIsogenous {A B} (Z A' B' : F) (φ : Isogeny F) : Mapping (.weierstrass A B)
  | elligator2 {J K} (Z : F) : Mapping (.montgomery J K)
  | elligator2Edwards {a d} (Z J K : F) (rational : F × F → Ratios F) : Mapping (.edwards a d)

/-- 6.2: `map_to_curve`. The third case is 6.6.3 and the last 6.8.2. -/
def Mapping.map (sqrt : F → F) : {E : Curve F} → Mapping E → F → E.Point
  | .weierstrass A B, svdw Z, u => some (Rfc9380Second.svdw sqrt A B Z u)
  | .weierstrass A B, sswu Z, u => some (Rfc9380Second.sswu sqrt A B Z u)
  | _, sswuIsogenous Z A' B' φ, u => φ.map (some (Rfc9380Second.sswu sqrt A' B' Z u))
  | .montgomery J K, elligator2 Z, u => some (Rfc9380Second.elligator2 sqrt J K Z u)
  | _, elligator2Edwards Z J K rational, u => (rational (Rfc9380Second.elligator2 sqrt J K Z u)).edwards

/-! ## 8 Suites for hashing -/

/-- 8.10. -/
structure SuiteId where
  (curve hash map encoding : String)

def SuiteId.fields (id : SuiteId) : List String := [id.curve, id.hash, id.map, id.encoding]

def SuiteId.bytes (id : SuiteId) : Bytes := id.fields.flatMap fun f => ascii f ++ [0x5F]

def SuiteId.Valid (id : SuiteId) : Prop :=
  (∀ f ∈ id.fields, f.toList.length ≤ 64 ∧ ∀ c ∈ f.toList, 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E ∧ c.toNat ≠ 0x5F) ∧
    ':' ∈ id.hash.toList ∧ (['R', 'O'] <+: id.encoding.toList ∨ ['N', 'U'] <+: id.encoding.toList)

def Expander.id : Expander → String
  | xmd name _ => "XMD:" ++ name
  | xof name _ => "XOF:" ++ name

def Mapping.id : {E : Curve F} → Mapping E → String
  | _, svdw _ => "SVDW"
  | _, sswu _ | _, sswuIsogenous .. => "SSWU"
  | _, elligator2 _ | _, elligator2Edwards .. => "ELL2"

def Encoding.id : Encoding → String
  | nonuniform => "NU"
  | uniform => "RO"

/-- 8: the parameters that the two suites for a curve share. `p` and `m` belong to `F`. -/
structure Suite (F : Type) where
  name : String
  E : Curve F
  (k L : Nat)
  expander : Expander
  f : Mapping E
  hEff : Nat

namespace Suite
variable (S : Suite F) (sqrt : F → F)

/-- 8.10. -/
def id (e : Encoding) : SuiteId := ⟨S.name, S.expander.id, S.f.id, e.id⟩

/-- 7. -/
def clearCofactor : S.E.Point → S.E.Point := S.E.mul S.hEff

/-- 8.1: `hash_to_field` with the parameters of the suite. -/
def hash (DST : Tag) (msg : Bytes) (count : Nat) : Except Abort (Vector F count) :=
  hashToField F S.L (S.expander.expand S.k) DST msg count

/-- 3. -/
def encode (e : Encoding) (DST : Tag) (msg : Bytes) : Except Abort S.E.Point :=
  (S.hash DST msg e.count).map fun u => S.clearCofactor <| match e, u.map (S.f.map sqrt) with
    | .nonuniform, Q => Q[0]'(by decide)
    | .uniform, Q => S.E.add (Q[0]'(by decide)) (Q[1]'(by decide))

/-- 5, 5.3.1: the conditions on the lengths. -/
def Lengths : Prop :=
  S.L = elementLength (p F) S.k ∧ match S.expander with
    | .xmd _ H => 2 * S.k ≤ 8 * H.L
    | .xof .. => True

end Suite

/-- 8.2. -/
def p256 : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
instance : NeZero p256 := ⟨by decide +kernel⟩

def P256 : Suite (GF p256) where
  name := "P256"
  E := .weierstrass (-3) 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  k := 128
  L := 48
  expander := .xmd "SHA-256" Fips180.SHA256.bytes
  f := .sswu (-10)
  hEff := 1

/-- 8.3. -/
def p384 : Nat := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1
instance : NeZero p384 := ⟨by decide +kernel⟩

def P384 : Suite (GF p384) where
  name := "P384"
  E := .weierstrass (-3)
    0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  k := 192
  L := 72
  expander := .xmd "SHA-384" Fips180.SHA384.bytes
  f := .sswu (-12)
  hEff := 1

/-- 8.4. -/
def p521 : Nat := 2 ^ 521 - 1
instance : NeZero p521 := ⟨by decide +kernel⟩

def P521 : Suite (GF p521) where
  name := "P521"
  E := .weierstrass (-3)
    0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
  k := 256
  L := 98
  expander := .xmd "SHA-512" Fips180.SHA512.bytes
  f := .sswu (-4)
  hEff := 1

/-- 8.5. -/
def curve25519 : Suite Rfc7748.F25519 where
  name := "curve25519"
  E := .montgomery 486662 1
  k := 128
  L := 48
  expander := .xmd "SHA-512" Fips180.SHA512.bytes
  f := .elligator2 2
  hEff := 8

def edwards25519 : Suite Rfc7748.F25519 :=
  { curve25519 with
    name := "edwards25519"
    E := .edwards (-1) 0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3
    f := .elligator2Edwards 2 Rfc7748.curve25519.A Rfc7748.curve25519.B (birational Rfc7748.sqrtMinus486664) }

/-- 8.6. -/
def curve448 : Suite Rfc7748.F448 where
  name := "curve448"
  E := .montgomery 156326 1
  k := 224
  L := 84
  expander := .xof "SHAKE256" SHAKE256
  f := .elligator2 (-1)
  hEff := 4

def edwards448 : Suite Rfc7748.F448 :=
  { curve448 with
    name := "edwards448"
    E := .edwards 1 (-39081)
    f := .elligator2Edwards (-1) Rfc7748.curve448.A Rfc7748.curve448.B fourIsogeny }

/-- 8.7. -/
def pSecp256k1 : Nat := 2 ^ 256 - 2 ^ 32 - 2 ^ 9 - 2 ^ 8 - 2 ^ 7 - 2 ^ 6 - 2 ^ 4 - 1
instance : NeZero pSecp256k1 := ⟨by decide +kernel⟩

/-- E.1. -/
def isogenySecp256k1 : Isogeny (GF pSecp256k1) where
  xNum := [
    0x8e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38daaaaa8c7,
    0x7d3d4c80bc321d5b9f315cea7fd44c5d595d2fc0bf63b92dfff1044f17c6581,
    0x534c328d23f234e6e2a413deca25caece4506144037c40314ecbd0b53d9dd262,
    0x8e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38daaaaa88c]
  xDen := [
    0xd35771193d94918a9ca34ccbb7b640dd86cd409542f8487d9fe6b745781eb49b,
    0xedadc6f64383dc1df7c4b2d51b54225406d36b641f5e41bbc52a56612a8c6d14,
    1]
  yNum := [
    0x4bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684b8e38e23c,
    0xc75e0c32d5cb7c0fa9d0a54b12a0a6d5647ab046d686da6fdffc90fc201d71a3,
    0x29a6194691f91a73715209ef6512e576722830a201be2018a765e85a9ecee931,
    0x2f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f38e38d84]
  yDen := [
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff93b,
    0x7a06534bb8bdb49fd5e9e6632722c2989467c1bfc8e8d978dfb425d2685c2573,
    0x6484aa716545ca2cf3a70c3fa8fe337e0a3d21162f0d6299a7bf8192bfd2a76f,
    1]

/-- 8.7. -/
def secp256k1 : Suite (GF pSecp256k1) where
  name := "secp256k1"
  E := .weierstrass 0 7
  k := 128
  L := 48
  expander := .xmd "SHA-256" Fips180.SHA256.bytes
  f := .sswuIsogenous (-11) 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533 1771 isogenySecp256k1
  hEff := 1

/-- 8.8.1. -/
def pBls : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
instance : NeZero pBls := ⟨by decide +kernel⟩

/-- E.2. -/
def isogenyG1 : Isogeny (GF pBls) where
  xNum := [
    0x11a05f2b1e833340b809101dd99815856b303e88a2d7005ff2627b56cdb4e2c85610c2d5f2e62d6eaeac1662734649b7,
    0x17294ed3e943ab2f0588bab22147a81c7c17e75b2f6a8417f565e33c70d1e86b4838f2a6f318c356e834eef1b3cb83bb,
    0xd54005db97678ec1d1048c5d10a9a1bce032473295983e56878e501ec68e25c958c3e3d2a09729fe0179f9dac9edcb0,
    0x1778e7166fcc6db74e0609d307e55412d7f5e4656a8dbf25f1b33289f1b330835336e25ce3107193c5b388641d9b6861,
    0xe99726a3199f4436642b4b3e4118e5499db995a1257fb3f086eeb65982fac18985a286f301e77c451154ce9ac8895d9,
    0x1630c3250d7313ff01d1201bf7a74ab5db3cb17dd952799b9ed3ab9097e68f90a0870d2dcae73d19cd13c1c66f652983,
    0xd6ed6553fe44d296a3726c38ae652bfb11586264f0f8ce19008e218f9c86b2a8da25128c1052ecaddd7f225a139ed84,
    0x17b81e7701abdbe2e8743884d1117e53356de5ab275b4db1a682c62ef0f2753339b7c8f8c8f475af9ccb5618e3f0c88e,
    0x80d3cf1f9a78fc47b90b33563be990dc43b756ce79f5574a2c596c928c5d1de4fa295f296b74e956d71986a8497e317,
    0x169b1f8e1bcfa7c42e0c37515d138f22dd2ecb803a0c5c99676314baf4bb1b7fa3190b2edc0327797f241067be390c9e,
    0x10321da079ce07e272d8ec09d2565b0dfa7dccdde6787f96d50af36003b14866f69b771f8c285decca67df3f1605fb7b,
    0x6e08c248e260e70bd1e962381edee3d31d79d7e22c837bc23c0bf1bc24c6b68c24b1b80b64d391fa9c8ba2e8ba2d229]
  xDen := [
    0x8ca8d548cff19ae18b2e62f4bd3fa6f01d5ef4ba35b48ba9c9588617fc8ac62b558d681be343df8993cf9fa40d21b1c,
    0x12561a5deb559c4348b4711298e536367041e8ca0cf0800c0126c2588c48bf5713daa8846cb026e9e5c8276ec82b3bff,
    0xb2962fe57a3225e8137e629bff2991f6f89416f5a718cd1fca64e00b11aceacd6a3d0967c94fedcfcc239ba5cb83e19,
    0x3425581a58ae2fec83aafef7c40eb545b08243f16b1655154cca8abc28d6fd04976d5243eecf5c4130de8938dc62cd8,
    0x13a8e162022914a80a6f1d5f43e7a07dffdfc759a12062bb8d6b44e833b306da9bd29ba81f35781d539d395b3532a21e,
    0xe7355f8e4e667b955390f7f0506c6e9395735e9ce9cad4d0a43bcef24b8982f7400d24bc4228f11c02df9a29f6304a5,
    0x772caacf16936190f3e0c63e0596721570f5799af53a1894e2e073062aede9cea73b3538f0de06cec2574496ee84a3a,
    0x14a7ac2a9d64a8b230b3f5b074cf01996e7f63c21bca68a81996e1cdf9822c580fa5b9489d11e2d311f7d99bbdcc5a5e,
    0xa10ecf6ada54f825e920b3dafc7a3cce07f8d1d7161366b74100da67f39883503826692abba43704776ec3a79a1d641,
    0x95fc13ab9e92ad4476d6e3eb3a56680f682b4ee96f7d03776df533978f31c1593174e4b4b7865002d6384d168ecdd0a,
    1]
  yNum := [
    0x90d97c81ba24ee0259d1f094980dcfa11ad138e48a869522b52af6c956543d3cd0c7aee9b3ba3c2be9845719707bb33,
    0x134996a104ee5811d51036d776fb46831223e96c254f383d0f906343eb67ad34d6c56711962fa8bfe097e75a2e41c696,
    0xcc786baa966e66f4a384c86a3b49942552e2d658a31ce2c344be4b91400da7d26d521628b00523b8dfe240c72de1f6,
    0x1f86376e8981c217898751ad8746757d42aa7b90eeb791c09e4a3ec03251cf9de405aba9ec61deca6355c77b0e5f4cb,
    0x8cc03fdefe0ff135caf4fe2a21529c4195536fbe3ce50b879833fd221351adc2ee7f8dc099040a841b6daecf2e8fedb,
    0x16603fca40634b6a2211e11db8f0a6a074a7d0d4afadb7bd76505c3d3ad5544e203f6326c95a807299b23ab13633a5f0,
    0x4ab0b9bcfac1bbcb2c977d027796b3ce75bb8ca2be184cb5231413c4d634f3747a87ac2460f415ec961f8855fe9d6f2,
    0x987c8d5333ab86fde9926bd2ca6c674170a05bfe3bdd81ffd038da6c26c842642f64550fedfe935a15e4ca31870fb29,
    0x9fc4018bd96684be88c9e221e4da1bb8f3abd16679dc26c1e8b6e6a1f20cabe69d65201c78607a360370e577bdba587,
    0xe1bba7a1186bdb5223abde7ada14a23c42a0ca7915af6fe06985e7ed1e4d43b9b3f7055dd4eba6f2bafaaebca731c30,
    0x19713e47937cd1be0dfd0b8f1d43fb93cd2fcbcb6caf493fd1183e416389e61031bf3a5cce3fbafce813711ad011c132,
    0x18b46a908f36f6deb918c143fed2edcc523559b8aaf0c2462e6bfe7f911f643249d9cdf41b44d606ce07c8a4d0074d8e,
    0xb182cac101b9399d155096004f53f447aa7b12a3426b08ec02710e807b4633f06c851c1919211f20d4c04f00b971ef8,
    0x245a394ad1eca9b72fc00ae7be315dc757b3b080d4c158013e6632d3c40659cc6cf90ad1c232a6442d9d3f5db980133,
    0x5c129645e44cf1102a159f748c4a3fc5e673d81d7e86568d9ab0f5d396a7ce46ba1049b6579afb7866b1e715475224b,
    0x15e6be4e990f03ce4ea50b3b42df2eb5cb181d8f84965a3957add4fa95af01b2b665027efec01c7704b456be69c8b604]
  yDen := [
    0x16112c4c3a9c98b252181140fad0eae9601a6de578980be6eec3232b5be72e7a07f3688ef60c206d01479253b03663c1,
    0x1962d75c2381201e1a0cbd6c43c348b885c84ff731c4d59ca4a10356f453e01f78a4260763529e3532f6102c2e49a03d,
    0x58df3306640da276faaae7d6e8eb15778c4855551ae7f310c35a5dd279cd2eca6757cd636f96f891e2538b53dbf67f2,
    0x16b7d288798e5395f20d23bf89edb4d1d115c5dbddbcd30e123da489e726af41727364f2c28297ada8d26d98445f5416,
    0xbe0e079545f43e4b00cc912f8228ddcc6d19c9f0f69bbb0542eda0fc9dec916a20b15dc0fd2ededda39142311a5001d,
    0x8d9e5297186db2d9fb266eaac783182b70152c65550d881c5ecd87b6f0f5a6449f38db9dfa9cce202c6477faaf9b7ac,
    0x166007c08a99db2fc3ba8734ace9824b5eecfdfa8d0cf8ef5dd365bc400a0051d5fa9c01a58b1fb93d1a1399126a775c,
    0x16a3ef08be3ea7ea03bcddfabba6ff6ee5a4375efa1f4fd7feb34fd206357132b920f5b00801dee460ee415a15812ed9,
    0x1866c8ed336c61231a1be54fd1d74cc4f9fb0ce4c6af5920abc5750c4bf39b4852cfe2f7bb9248836b233d9d55535d4a,
    0x167a55cda70a6e1cea820597d94a84903216f763e13d87bb5308592e7ea7d4fbc7385ea3d529b35e346ef48bb8913f55,
    0x4d2f259eea405bd48f010a01ad2911d9c6dd039bb61a6290e591b36e636a5c871a5c29f4f83060400f8b49cba8f6aa8,
    0xaccbb67481d033ff5852c1e48c50c477f94ff8aefce42d28c0f9a88cea7913516f968986f7ebbea9684b529e2561092,
    0xad6b9514c767fe3c3613144b45f1496543346d98adf02267d5ceef9a00d9b8693000763e3b90ac11e99b138573345cc,
    0x2660400eb2e4f3b628bdd0d53cd76f2bf565b94e72927c1cb748df27942480e420517bd8714cc80d1fadc1326ed06f7,
    0xe0fa1d816ddc03e6b24255e0d7819c171c40f65e273b853324efcd6356caa205ca2f570f13497804415473a1d634b8f,
    1]

/-- 8.8.1. -/
def BLS12381G1 : Suite (GF pBls) where
  name := "BLS12381G1"
  E := .weierstrass 0 4
  k := 128
  L := 64
  expander := .xmd "SHA-256" Fips180.SHA256.bytes
  f := .sswuIsogenous 11
    0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
    0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0
    isogenyG1
  hEff := 0xd201000000010001

/-- 8.8.2: the base field. -/
abbrev Fp2 := Quadratic (-1 : GF pBls)

/-- E.3. -/
def isogenyG2 : Isogeny Fp2 where
  xNum := [
    ⟨0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6,
     0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6⟩,
    ⟨0,
     0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a⟩,
    ⟨0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e,
     0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d⟩,
    ⟨0x171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1,
     0⟩]
  xDen := [
    ⟨0,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63⟩,
    ⟨0xc,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f⟩,
    1]
  yNum := [
    ⟨0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706,
     0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706⟩,
    ⟨0,
     0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be⟩,
    ⟨0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c,
     0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f⟩,
    ⟨0x124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286b0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10,
     0⟩]
  yDen := [
    ⟨0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb⟩,
    ⟨0,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3⟩,
    ⟨0x12,
     0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99⟩,
    1]

/-- 8.8.2. -/
def BLS12381G2 : Suite Fp2 where
  name := "BLS12381G2"
  E := .weierstrass 0 ⟨4, 4⟩
  k := 128
  L := 64
  expander := .xmd "SHA-256" Fips180.SHA256.bytes
  f := .sswuIsogenous ⟨-2, -1⟩ ⟨0, 240⟩ ⟨1012, 1012⟩ isogenyG2
  hEff := 0xbc69f08f2ee75b3584c6a0ea91b352888e2a8e9145ad7689986ff031508ffe1329c2f178731db956d82bf015d1212b02ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551

/-- 8.9: the suggested `k`, `ceil(log2(r) / 2)`. -/
def securityLevel (r : Nat) : Nat := ceilDiv (ceilLog2 r) 2

/-! ## 10 Security considerations -/

section
variable {α : Type} (H : Bytes → α) (DST_ext msg : Bytes)

/-- 10.7: the first three methods, for a function `H` with any kind of result. -/
def Hso : α := H (msg ++ DST_ext)
def Hps : α := H (DST_ext ++ msg ++ [0])
def Hpo : α := H (DST_ext ++ msg)

end

/-- 10.7: the fourth method. -/
def keyPreimage (DST_ext : Bytes) : Bytes := ascii "DERIVE-HMAC-KEY-" ++ DST_ext ++ [0]

def Hro (H : Hash) (DST_ext msg : Bytes) : Except Abort (Vector Byte H.L) :=
  have := H.sizes
  if h : (keyPreimage DST_ext).length < H.max ∧ H.B + msg.length < H.max then
    .ok (Rfc2104.HMAC H (H (keyPreimage DST_ext) h.1) msg)
  else .error .inputTooLong

/-! ## B, C Hashing to ristretto255 and decaf448 -/

/-- B. -/
def hashToRistretto255 (expand : Expand) (DST : Tag) (msg : Bytes) : Except Abort Rfc9496.ristretto255.Element :=
  (expand msg DST 64).map Rfc9496.ristretto255.Derive

def ristretto255Id (X : Expander) : SuiteId := ⟨"ristretto255", X.id, "R255MAP", "RO"⟩

/-- C. -/
def hashToDecaf448 (expand : Expand) (DST : Tag) (msg : Bytes) : Except Abort Rfc9496.decaf448.Element :=
  (expand msg DST 112).map Rfc9496.decaf448.Derive

def decaf448Id (X : Expander) : SuiteId := ⟨"decaf448", X.id, "D448MAP", "RO"⟩

/-! ## D Rational maps -/

/-- D.1: the Montgomery curve of a twisted Edwards curve, and the converse. -/
def montgomeryOfEdwards (a d : F) : F × F := (2 * (a + d) / (a - d), 4 / (a - d))
def edwardsOfMontgomery (J K : F) : F × F := ((J + 2) / K, (J - 2) / K)

/-- D.1: `monty_to_edw_generic`, with one inversion. -/
def montyToEdw : F × F → F × F
  | (s, t) => let r := inv0 ((s + 1) * t); (r * (s + 1) * s, if r = 0 then 1 else r * t * (s - 1))

/-- D.1: the inverse map. -/
def edwToMonty : F × F → Option (F × F)
  | (v, w) => if v = 0 ∨ w = 1 then none else some ((1 + w) / (1 - w), (1 + w) / (v * (1 - w)))

/-- D.2. -/
def weierstrassOfMontgomery (J K : F) : F × F :=
  ((3 - J ^ 2) / (3 * K ^ 2), J * (2 * J ^ 2 - 3 ^ 2) / (3 * K) ^ 3)
def montyToWeierstrass (J K : F) : F × F → F × F
  | (s, t) => (s / K + J / (3 * K), t / K)
def weierstrassToMonty (J K : F) : F × F → F × F
  | (x, y) => (K * x - J / 3, K * y)

/-! ## F Straight-line implementations of deterministic mappings -/

/-- F.2.1.1, I.4: the exponent of 2 in `n`, which is `c1` for `n = q - 1`. -/
def twos (n : Nat) : Nat := if n % 2 = 0 ∧ n ≠ 0 then twos (n / 2) + 1 else 0
termination_by n
decreasing_by omega

/-- F.2.1.1, I.4: `c2`. -/
def oddPart (F : Type) [Entries F] : Nat := (q F - 1) / 2 ^ twos (q F - 1)

/-- F.2.1.1, I.4: the loop that the two procedures share, from `i` down to 2. It keeps `z^2 / t` fixed and
halves the bound on the order of `t`. -/
def descend : (i : Nat) → (z t c : F) → F
  | j + 2, z, t, c =>
    if t ^ 2 ^ j = 1 then descend (j + 1) z t (c ^ 2) else descend (j + 1) (z * c) (t * c ^ 2) (c ^ 2)
  | _, z, _, _ => z

/-- F.2.1.1. -/
def sqrtRatio (Z u v : F) : Bool × F :=
  let s := twos (q F - 1)
  let w := (u * v ^ (2 * (2 ^ s - 1) + 1)) ^ ((oddPart F - 1) / 2) * v ^ (2 ^ s - 1)
  let (z, t, c) := (w * u, w ^ 2 * u * v, Z ^ oddPart F)
  if t ^ 2 ^ (s - 1) = 1 then (true, descend s z t c)
  else (false, descend s (z * Z ^ ((oddPart F + 1) / 2)) (t * c) c)

/-- F.2.1.2, G.2.3: a candidate for the root of `n / d` if `q = 3 (mod 4)`. -/
def root3 (n d : F) : F := (n * d ^ 3) ^ ((q F - 3) / 4) * (n * d)

/-- F.2.1.3, G.2.1: the same for `q = 5 (mod 8)`, up to a factor `sqrt(-1)`. -/
def root5 (n d : F) : F := (n * d ^ 7) ^ ((q F - 5) / 8) * (n * d ^ 3)

/-- F.2.1.2, with `c2 = sqrt(-Z)`. -/
def sqrtRatio3mod4 (c2 u v : F) : Bool × F :=
  let y := root3 u v
  if y ^ 2 * v = u then (true, y) else (false, y * c2)

/-- F.2.1.3, with `i = sqrt(-1)` and `c3 = sqrt(Z / i)`. -/
def sqrtRatio5mod8 (Z i c3 u v : F) : Bool × F :=
  let turn (y n : F) := if (y * i) ^ 2 * v = n then y * i else y
  let y := turn (root5 u v) u
  if y ^ 2 * v = u then (true, y) else (false, turn (y * c3) (Z * u))

/-- F.1, with `c3` as in 6.6.1. -/
def svdwStraight (sqrt : F → F) (A B Z c3 u : F) : F × F :=
  let t := u ^ 2 * g A B Z
  let r := inv0 ((1 - t) * (1 + t))
  let δ := u * (1 - t) * r * c3
  let x := if isSquare (g A B (-Z / 2 - δ)) then -Z / 2 - δ else if isSquare (g A B (-Z / 2 + δ)) then -Z / 2 + δ
    else ((1 + t) ^ 2 * r) ^ 2 * (-4 * g A B Z / (3 * Z ^ 2 + 4 * A)) + Z
  (x, signed (sgn0 u) (sqrt (g A B x)))

/-- F.2: `x1 = n / d`. -/
def sswuStraight (ratio : F → F → Bool × F) (A B Z u : F) : F × F :=
  let t := Z * u ^ 2
  let n := B * (t ^ 2 + t + 1)
  let d := A * if t ^ 2 + t = 0 then Z else -(t ^ 2 + t)
  match ratio (n ^ 3 + A * n * d ^ 2 + B * d ^ 3) (d ^ 3) with
  | (true, y) => (n / d, signed (sgn0 u) y)
  | (false, y) => (t * n / d, signed (sgn0 u) (t * u * y))

/-- F.3. -/
def elligator2Straight (sqrt : F → F) (J K Z u : F) : F × F :=
  let t := if Z * u ^ 2 = -1 then 0 else Z * u ^ 2
  let x := -(J / K) * inv0 (t + 1)
  let gx := x ^ 3 + J / K * x ^ 2 + 1 / K ^ 2 * x
  if isSquare gx then (x * K, signed true (sqrt gx) * K) else ((-x - J / K) * K, signed false (sqrt (t * gx)) * K)

/-! ## G Curve-specific optimized procedures -/

/-- G.1. -/
def Ratios.affine (R : Ratios F) : F × F := (R.xn / R.xd, R.yn / R.yd)
def Ratios.homogeneous (R : Ratios F) : F × F × F := (R.xn * R.yd, R.yn * R.xd, R.xd * R.yd)
def Ratios.jacobian (R : Ratios F) : F × F × F :=
  (R.xn * R.xd * R.yd ^ 2, R.yn * R.yd ^ 2 * R.xd ^ 3, R.xd * R.yd)
def affineOfHomogeneous : F × F × F → F × F
  | (X, Y, Z) => (X / Z, Y / Z)
def affineOfJacobian : F × F × F → F × F
  | (X, Y, Z) => (X / Z ^ 2, Y / Z ^ 3)
def projectiveOfAffine : F × F → F × F × F
  | (x, y) => (x, y, 1)

/-- G.2.1, G.2.6: the numerators of `x` and the value of `y`, where `g(x1) = n / d` and `t = 2 * u^2`. -/
def choose5 (i J u t n d : F) : F × F :=
  let fix (y n : F) := if y ^ 2 * d = n then y else y * i
  let y₁ := fix (root5 n d) n
  if y₁ ^ 2 * d = n then (-J, signed true y₁)
  else (-J * t, signed false (fix (root5 n d * u * 2 ^ ((q F + 3) / 8)) (n * t)))

/-- G.2.3, G.2.5: the same, where `t` is `u^2`, or 0 if that is 1. -/
def choose3 (J u t n d : F) : F × F :=
  let y₁ := root3 n d
  if y₁ ^ 2 * d = n then (-J, signed true y₁) else (t * J, signed false (if u ^ 2 = 1 then 0 else y₁ * u))

/-- G.2.1, with `i = sqrt(-1)`. -/
def elligator2Curve25519 (i J u : F) : Ratios F :=
  let t := 2 * u ^ 2
  let (xn, y) := choose5 i J u t (-J * ((t + 1) ^ 2 - J ^ 2 * t)) ((t + 1) ^ 3)
  ⟨xn, t + 1, y, 1⟩

/-- G.2.2, G.2.4: the identity where a denominator is zero. -/
def Ratios.orIdentity (R : Ratios F) : Ratios F := if R.xd * R.yd = 0 then ⟨0, 1, 1, 1⟩ else R

/-- G.2.2, with `c1 = sqrt(-486664)`. -/
def elligator2Edwards25519 (i c1 J u : F) : Ratios F :=
  let M := elligator2Curve25519 i J u
  Ratios.orIdentity ⟨c1 * M.xn * M.yd, M.xd * M.yn, M.xn - M.xd, M.xn + M.xd⟩

/-- G.2.3. -/
def elligator2Curve448 (J u : F) : Ratios F :=
  let t := if u ^ 2 = 1 then 0 else u ^ 2
  let (xn, y) := choose3 J u t (-J * ((1 - t) ^ 2 + J ^ 2 * t)) ((1 - t) ^ 3)
  ⟨xn, 1 - t, y, 1⟩

/-- G.2.4: `fourIsogeny` with its denominators cleared. -/
def elligator2Edwards448 (J u : F) : Ratios F :=
  let ⟨xn, xd, yn, yd⟩ := elligator2Curve448 J u
  let e := (xn ^ 2 - xd ^ 2) ^ 2 * yd ^ 2
  Ratios.orIdentity ⟨4 * yn * yd * xd ^ 2 * (xn ^ 2 - xd ^ 2), e + 4 * yn ^ 2 * xd ^ 4,
    xn * (4 * yn ^ 2 * xd ^ 4 - e), xn * e - 2 * yn ^ 2 * xd ^ 3 * (xn ^ 2 + xd ^ 2)⟩

/-- G.2.5, G.2.6: the numerator of `g(x1)` over the denominator `xd^3 * K^2`, where `x1 = -J / xd`. -/
def numerator (J K xd : F) : F := -J * (K ^ 2 * J ^ 2 - J ^ 2 * K * xd + xd ^ 2)

/-- G.2.5. -/
def elligator2_3mod4 (J K u : F) : Ratios F :=
  let t := if u ^ 2 = 1 then 0 else u ^ 2
  let xd := (1 - t) * K
  let (xn, y) := choose3 J u t (numerator J K xd) (xd ^ 3 * K ^ 2)
  ⟨xn * K, xd, y * K, 1⟩

/-- G.2.6. -/
def elligator2_5mod8 (i J K u : F) : Ratios F :=
  let t := 2 * u ^ 2
  let xd := (t + 1) * K
  let (xn, y) := choose5 i J u t (numerator J K xd) (xd ^ 3 * K ^ 2)
  ⟨xn * K, xd, y * K, 1⟩

/-- G.3. -/
def frobenius (x : Fp2) : Fp2 := ⟨x.a, -x.b⟩

def psi (R : Ratios Fp2) : Ratios Fp2 :=
  ⟨frobenius R.xn / (1 + Quadratic.I) ^ ((pBls - 1) / 3), frobenius R.xd,
    frobenius R.yn / (1 + Quadratic.I) ^ ((pBls - 1) / 2), frobenius R.yd⟩

def psi2 (R : Ratios Fp2) : Ratios Fp2 := { R with xn := R.xn / 2 ^ ((pBls - 1) / 3), yn := -R.yn }

/-- G.3: a map of ratios on points, which fixes the identity. -/
def onPoints (f : Ratios F → Ratios F) : Option (F × F) → Option (F × F) :=
  Option.map fun (x, y) => (f ⟨x, 1, y, 1⟩).affine

/-- G.3: `(c1^2 - c1 - 1) * P + (c1 - 1) * psi(P) + psi2(2 * P)`, written with `c = -c1`. -/
def clearCofactorG2 (P : Option (Fp2 × Fp2)) : Option (Fp2 × Fp2) :=
  let E : Weierstrass Fp2 := ⟨0, ⟨4, 4⟩⟩
  let c := 0xd201000000010000
  E.add (E.add (E.mul (c ^ 2 + c - 1) P) (Weierstrass.neg (E.mul (c + 1) (onPoints psi P))))
    (onPoints psi2 (E.mul 2 P))

/-! ## H Parameter generation -/

/-- H: the candidates for `Z`, in the order `start, -start, start + 1, -(start + 1), …`. -/
def candidate (start : F) (n : Nat) : F :=
  let c := start + iterate (· + ·) 0 1 (n / 2)
  if n % 2 = 0 then c else -c

/-- H: `Z` is the first candidate that meets the criteria. These are `SvdwCriteria A B`, `SswuZ A B` and
`¬isSquare ·` for H.1, H.2 and H.3. -/
def Recommended (Criteria : F → Prop) (start Z : F) : Prop :=
  ∃ n, candidate start n = Z ∧ Criteria Z ∧ ∀ k < n, ¬Criteria (candidate start k)

/-! ## I sqrt and is_square functions -/

/-- I.1. -/
def sqrt3mod4 (x : F) : F := x ^ ((q F + 1) / 4)

/-- I.2, with `i = sqrt(-1)`. -/
def sqrt5mod8 (i x : F) : F :=
  let r := x ^ ((q F + 3) / 8)
  if r ^ 2 = x then r else r * i

/-- I.3: the first of three multiples of `r` that is a root, and otherwise `r`. -/
def sqrt9mod16 (c1 c2 c3 x : F) : F :=
  let r := x ^ ((q F + 7) / 16)
  ([c2 * r, c3 * r, c1 * r].find? (· ^ 2 = x)).elim r id

/-- I.4, with the non-square `c4`. -/
def tonelliShanks (c4 x : F) : F :=
  let w := x ^ ((oddPart F - 1) / 2)
  descend (twos (q F - 1)) (w * x) (w ^ 2 * x) (c4 ^ oddPart F)

/-- I.5: Euler's criterion for the norm. -/
def isSquareQuadratic {p : Nat} [NeZero p] {n : GF p} (x : Quadratic n) : Bool := x.norm ^ ((p - 1) / 2) ≠ -1

end Standards.Rfc9380Second
