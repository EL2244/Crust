import Standards.Sp800186Second
import Standards.Fips180.Fast
import Standards.Fips198
import Standards.Sp80038b
import Standards.Rfc3394
import Standards.X690

/-!
# SEC 1, Elliptic Curve Cryptography, version 2.0 (May 2009), second text

The point `O` is `none`. Elsewhere `none` is "invalid" or "failure". A bar over a name in the text is a prime here.
-/
namespace Standards.Sec1Second
open Sp800186Second (PolyBasis terms tonelliShanks solveQuadratic)

/-! ## 2.1 Finite fields -/

/-- 2.1: the two types of field. The reduction polynomial is `x^m + r`. -/
inductive Field where
  | prime (p : Nat) (nonzero : NeZero p)
  | binary (m : Nat) (nonzero : NeZero m) (r : BitVec m) (odd : m % 2 = 1)

/-- A.3: `⌈log₂ n⌉`. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2; split
  · omega
  · have := Nat.lt_log2_self (n := n - 1); omega

namespace Field

/-- 2.1. -/
def q : Field → Nat
  | .prime p _ => p
  | .binary m .. => 2 ^ m

/-- 2.1.1, 2.1.2. -/
def Element : Field → Type
  | .prime p _ => GF p
  | .binary _ _ r _ => PolyBasis r

instance : (K : Field) → DecidableEq K.Element
  | .prime p _ => inferInstanceAs (DecidableEq (GF p))
  | .binary _ _ r _ => inferInstanceAs (DecidableEq (PolyBasis r))

/-- 2.1.1, 2.1.2: the sizes that should be used. -/
def primeSizes : List Nat := [192, 224, 256, 384, 521]
def binarySizes : List Nat := [163, 233, 239, 283, 409, 571]

/-- Table 1. -/
def reductionPolynomials : Nat → List Nat
  | 163 => [terms [163, 7, 6, 3, 0]]
  | 233 => [terms [233, 74, 0]]
  | 239 => [terms [239, 36, 0], terms [239, 158, 0]]
  | 283 => [terms [283, 12, 7, 5, 0]]
  | 409 => [terms [409, 87, 0]]
  | 571 => [terms [571, 10, 5, 2, 0]]
  | _ => []

/-- 2.2. -/
abbrev Affine (K : Field) := K.Element × K.Element
abbrev Point (K : Field) := Option K.Affine

/-- 2.3.5: `⌈(log₂ q) / 8⌉`. -/
def mlen (K : Field) : Nat := ceilDiv (ceilLog2 K.q) 8

theorem q_le (K : Field) : K.q ≤ 2 ^ (8 * K.mlen) :=
  Nat.le_trans (le_two_pow_ceilLog2 _) (Nat.pow_le_pow_right (by omega) (Nat.mul_comm 8 _ ▸ le_ceilDiv_mul _ 8))

end Field

/-! ## 2.2 Elliptic curves -/

/-- 2.2.2: the addition rule. -/
def binaryAdd {m : Nat} {r : BitVec m} (a : PolyBasis r) :
    Option (PolyBasis r × PolyBasis r) → Option (PolyBasis r × PolyBasis r) → Option (PolyBasis r × PolyBasis r)
  -- 1.
  | none, none => none
  -- 2.
  | some P, none => some P
  | none, some P => some P
  | some (x₁, y₁), some (x₂, y₂) =>
    -- 3.
    if x₂ = x₁ ∧ y₂ = x₁ + y₁ then none
    -- 4.
    else if x₁ ≠ x₂ then
      let l := (y₁ + y₂) / (x₁ + x₂)
      let x₃ := l ^ 2 + l + x₁ + x₂ + a
      some (x₃, l * (x₁ + x₃) + x₃ + y₁)
    -- 5.
    else
      let l := x₁ + y₁ / x₁
      let x₃ := l ^ 2 + l + a
      some (x₃, x₁ ^ 2 + (l + 1) * x₃)

/-- 2.2.1, 2.2.2. -/
structure Curve (K : Field) where
  (a b : K.Element)

namespace Curve

/-- 2.2.1, 2.2.2: the defining equation. -/
def equation : {K : Field} → Curve K → K.Affine → Bool
  | .prime p _, ⟨a, b⟩, (x, y) =>
    let (a, b, x, y) : GF p × GF p × GF p × GF p := (a, b, x, y)
    y ^ 2 = x ^ 3 + a * x + b
  | .binary _ _ r _, ⟨a, b⟩, (x, y) =>
    let (a, b, x, y) : PolyBasis r × PolyBasis r × PolyBasis r × PolyBasis r := (a, b, x, y)
    y ^ 2 + x * y = x ^ 3 + a * x ^ 2 + b

def add : {K : Field} → Curve K → K.Point → K.Point → K.Point
  | .prime p _, E => Weierstrass.add (F := GF p) ⟨E.a, E.b⟩
  | .binary _ _ r _, E => binaryAdd (r := r) E.a

def neg : {K : Field} → K.Point → K.Point
  | _, none => none
  | .prime p _, some (x, (y : GF p)) => some (x, (-y : GF p))
  | .binary _ _ r _, some ((x : PolyBasis r), (y : PolyBasis r)) => some (x, (x + y : PolyBasis r))

def mul {K : Field} (E : Curve K) (k : Nat) (P : K.Point) : K.Point := iterate E.add none P k

end Curve

/-! ## 2.3 Data types and conversions -/

/-- 2.3: a string as a string of its length. -/
abbrev whole {α : Type} (X : List α) : Vector α X.length := first X.length X

/-- 2.3.1: the octet with these bits, the leftmost first. -/
def octet (bits : Fin 8 → Bool) : Byte := .ofNat 8 (natOfBitsMsb (Vector.ofFn bits))

/-- 2.3.1. -/
def bitsToOctets {blen : Nat} (B : Vector Bool blen) : Vector Byte (ceilDiv blen 8) :=
  let mlen := ceilDiv blen 8
  have := le_ceilDiv_mul blen 8
  -- 1., 2., 3.
  .ofFn fun i => octet fun j =>
    if h : 8 * mlen ≤ blen + 8 * i + j then B[blen + 8 * i + j - 8 * mlen] else 0

theorem ceilDiv_eight (n : Nat) : ceilDiv (8 * n) 8 = n := by unfold ceilDiv; omega

/-- 2.3.2. -/
def octetsToBits {mlen : Nat} (M : Vector Byte mlen) : Vector Bool (8 * mlen) :=
  -- 1., 2.
  .ofFn fun k => (bitsMsb M[k.val / 8])[k.val % 8]

/-- 2.3.7. -/
def integerToOctets (x mlen : Nat) (_h : x < 2 ^ (8 * mlen) := by bound) : Vector Byte mlen :=
  -- 1., 2.
  .ofFn fun i => .ofFin ((x / 256 ^ (mlen - 1 - i) : Nat) mod 256)

/-- 2.3.8. -/
def octetsToInteger (M : Bytes) : Nat :=
  -- 1., 2.
  natOfBytesBE M

/-- 2.3.5. -/
def elementToOctets : (K : Field) → K.Element → Vector Byte K.mlen
  -- 1.
  | .prime p h, a => integerToOctets (GF.val a) _ (Nat.lt_of_lt_of_le (Fin.isLt a) (Field.q_le (.prime p h)))
  -- 2., 2.1., 2.2., 2.3.
  | .binary m h r odd, (a : BitVec m) =>
    let mlen := (Field.binary m h r odd).mlen
    .ofFn fun i => octet fun j =>
      let k := 7 - j.val + 8 * (mlen - 1 - i.val)
      if h : k < m then a[k] else 0

theorem mlen_binary (m : Nat) (h : NeZero m) (r : BitVec m) (odd : m % 2 = 1) :
    m ≤ 8 * (Field.binary m h r odd).mlen :=
  (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 (Field.q_le (.binary m h r odd))

/-- 2.3.6. -/
def octetsToElement : (K : Field) → Vector Byte K.mlen → Option K.Element
  -- 1.
  | .prime p _, M => GF.ofNat? p (octetsToInteger M)
  -- 2.
  | .binary m h r odd, M =>
    let mlen := (Field.binary m h r odd).mlen
    have := mlen_binary m h r odd
    have := h.ne
    let a := Vector.ofFn fun i : Fin m => (bitsMsb M[mlen - 1 - i.val / 8])[7 - i.val % 8]
    if ((bitsMsb M[0]).toList.take (8 * mlen - m)).all (· = 0) then some (BitVec.ofNat m (natOfBitsLsb a)) else none

/-- 2.3.9. -/
def elementToInteger : (K : Field) → K.Element → Nat
  -- 1.
  | .prime _ _, a => GF.val a
  -- 2.
  | .binary .., a => BitVec.toNat a

/-- 2.3.3: step 2.2. -/
def compressedBit : (K : Field) → K.Affine → Bool
  -- 2.2.1.
  | .prime _ _, (_, y) => GF.val y % 2 = 1
  -- 2.2.2.
  | .binary _ _ r _, (x, y) =>
    let (x, y) : PolyBasis r × PolyBasis r := (x, y)
    if x = 0 then 0 else (y * x.inverse).constant

/-- 2.3.3. -/
def pointToOctets (K : Field) (compression : Bool) : K.Point → Bytes
  -- 1.
  | none => [0x00]
  | some (x, y) =>
    -- 2.
    if compression then
      -- 2.1.
      let X := elementToOctets K x
      -- 2.2.
      let y' := compressedBit K (x, y)
      -- 2.3.
      let Y : Byte := if y' = 0 then 0x02 else 0x03
      -- 2.4.
      [Y] ++ X
    -- 3.
    else
      -- 3.1.
      let X := elementToOctets K x
      -- 3.2.
      let Y := elementToOctets K y
      -- 3.3.
      [0x04] ++ X.toList ++ Y.toList

/-- 2.3.4: the `y_P` of step 2.4. -/
def recoverY : {K : Field} → Curve K → K.Element → Bool → Option K.Element
  | .prime p _, ⟨(a : GF p), (b : GF p)⟩, (x : GF p), y' => do
    -- 2.4.1.
    let α := x ^ 3 + a * x + b
    let β ← tonelliShanks α
    return (if β.val % 2 = y'.toNat then β else -β : GF p)
  | .binary m _ r odd, ⟨(a : PolyBasis r), (b : PolyBasis r)⟩, (x : PolyBasis r), y' => do
    -- 2.4.2.
    if x = 0 then return (b ^ 2 ^ (m - 1) : PolyBasis r)
    -- 2.4.3.
    let β := x + a + b * x.inverse ^ 2
    let z ← solveQuadratic m β odd
    return (if z.constant = y' then x * z else x * (z + 1) : PolyBasis r)

/-- 2.3.4. -/
def octetsToPoint {K : Field} (E : Curve K) (M : Bytes) : Option K.Point := do
  -- 1.
  if M = [0x00] then return none
  -- 2.
  if h : M.length = K.mlen + 1 then
    -- 2.1.
    let (Y, X) := (M[0], first K.mlen (M.drop 1))
    -- 2.2.
    let x ← octetsToElement K X
    -- 2.3.
    let y' : Bool ← if Y = 0x02 then some 0 else if Y = 0x03 then some 1 else none
    -- 2.4.
    let y ← recoverY E x y'
    -- 2.5.
    return some (x, y)
  -- 3.
  if h : M.length = 2 * K.mlen + 1 then
    -- 3.1.
    let (W, X, Y) := (M[0], first K.mlen (M.drop 1), first K.mlen (M.drop (1 + K.mlen)))
    -- 3.2.
    if W ≠ 0x04 then none
    -- 3.3.
    let x ← octetsToElement K X
    -- 3.4.
    let y ← octetsToElement K Y
    -- 3.5.
    if ¬E.equation (x, y) then none
    -- 3.6.
    return some (x, y)
  none

/-- 3.1.3.2, 3.2.2.1: the element that an integer stands for, if it is in the interval [0, p - 1] or, read by
2.3.9, a polynomial of degree at most `m - 1`. -/
def integerToElement : (K : Field) → Int → Option K.Element
  | .prime p _, x => Sp800186Second.element? p x
  | .binary _ _ r _, x => if 0 ≤ x then PolyBasis.read r x.toNat else none

/-! ## 3.5 Hash functions -/

/-- 3.5. -/
def hashmaxlen (Hash : Hash) : Nat := Hash.max - 1

def hash (Hash : Hash) (M : Bytes) : Option (Vector Byte Hash.L) :=
  -- 1.
  if h : M.length < hashmaxlen Hash then
    -- 2., 3., 4., 5.
    some (Hash M (by unfold hashmaxlen at h; omega))
  else none

def supportedHashes : List Hash :=
  [Fips180.SHA1.bytes, Fips180.SHA224.bytes, Fips180.SHA256.bytes, Fips180.SHA384.bytes, Fips180.SHA512.bytes]

/-! ## 3.1 Elliptic curve domain parameters -/

/-- 3.1.1, 3.1.2. -/
structure Domain where
  K : Field
  E : Curve K
  G : K.Affine
  n : Nat
  h : Nat
  [nonzero : NeZero n]

attribute [instance] Domain.nonzero

/-- 3.1.1.1: the security levels. -/
abbrev Level (t : Nat) : Prop := t ∈ [80, 112, 128, 192, 256]

/-- 3.1.1.1: the size of `p` in step 1. -/
def primeSize (t : Nat) (_ : Level t) : Nat := if t = 80 then 192 else if t = 256 then 521 else 2 * t

/-- 3.1.1.1: `r` is a prime factor of `k` with `log_n r > 19/20`. -/
def largeFactor (prime : Nat → Bool) (n k r : Nat) : Bool := prime r && r ∣ k && n ^ 19 < r ^ 20

/-- 3.1.1.1, 3.1.2.1: `n` is the prime order of `G` and `h` the cofactor, on a curve with `card` points. -/
def Domain.orders (T : Domain) (prime : Nat → Bool) (card : Nat) : Bool :=
  T.E.equation T.G && prime T.n && T.E.mul T.n T.G = none && T.h * T.n = card

/-- 3.1.1.1: whether the primitive may select these parameters. The curve has `card` points, and `r₁` and `r₂` are
the factors of `n - 1` and `n + 1`. -/
def generatedPrime (prime : Nat → Bool) (t : Nat) (p : Nat) [NeZero p] (a b : GF p) (G : GF p × GF p) (n h : Nat)
    [NeZero n] (card r₁ r₂ : Nat) (ht : Level t) : Bool :=
  -- 1.
  prime p && ceilLog2 p = primeSize t ht &&
  -- 2., 3.
  Domain.orders { K := .prime p inferInstance, E := ⟨a, b⟩, G, n, h } prime card &&
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 && card ≠ p && (between 1 99).all (fun B => p ^ B.val % n ≠ 1) && h ≤ 2 ^ (t / 8) &&
  largeFactor prime n (n - 1) r₁ && largeFactor prime n (n + 1) r₂

/-- 3.1.1.2.1: `⌊(√q + 1)² / n⌋`. -/
def hasseCofactor (q n : Nat) [NeZero n] : Nat := (q + 1 + (4 * q).sqrt) / n

/-- 3.1.1.2.1. -/
def validatePrime (prime : Nat → Bool) (t p : Nat) (a b xG yG : Int) (n h : Nat) (ht : Level t) : Bool := Id.run do
  -- 1.
  if hp : p % 2 = 1 ∧ prime p ∧ ceilLog2 p = primeSize t ht then
    have : NeZero p := ⟨by omega⟩
    -- 2.
    let some a := Sp800186Second.element? p a | return false
    let some b := Sp800186Second.element? p b | return false
    let some xG := Sp800186Second.element? p xG | return false
    let some yG := Sp800186Second.element? p yG | return false
    -- 3.
    if 4 * a ^ 3 + 27 * b ^ 2 = 0 then return false
    -- 4.
    if yG ^ 2 ≠ xG ^ 3 + a * xG + b then return false
    -- 5.
    if hn : n ≠ 0 ∧ prime n then
      have : NeZero n := ⟨hn.1⟩
      -- 6.
      if ¬(h ≤ 2 ^ (t / 8) ∧ h = hasseCofactor p n) then return false
      -- 7.
      if Curve.mul (K := .prime p inferInstance) ⟨a, b⟩ n (some (xG, yG)) ≠ none then return false
      -- 8.
      if (between 1 99).any (fun B => p ^ B.val % n = 1) ∨ n = p then return false
      -- 9.
      return true
  return false

/-- 3.1.2.1: the condition on `m` in step 1. -/
def binarySize (t m : Nat) (_ : Level t) : Bool :=
  match [112, 128, 192, 256, 512].find? (t < ·) with
  | some t' => m ∈ Field.binarySizes ∧ 2 * t < m ∧ m < 2 * t'
  | none => false

/-- 3.1.2.1, as 3.1.1.1. -/
def generatedBinary (prime : Nat → Bool) (t m : Nat) [NeZero m] (r : BitVec m) (odd : m % 2 = 1)
    (a b : PolyBasis r) (G : PolyBasis r × PolyBasis r) (n h : Nat) [NeZero n] (card r₁ r₂ : Nat) (ht : Level t) :
    Bool :=
  -- 1.
  binarySize t m ht &&
  -- 2.
  2 ^ m + r.toNat ∈ Field.reductionPolynomials m &&
  -- 3., 4.
  Domain.orders { K := .binary m inferInstance r odd, E := ⟨a, b⟩, G, n, h } prime card &&
  b ≠ 0 && card ≠ 2 ^ m && (between 1 (100 * m - 1)).all (fun B => 2 ^ B.val % n ≠ 1) && h ≤ 2 ^ (t / 8) &&
  largeFactor prime n (n - 1) r₁ && largeFactor prime n (n + 1) r₂

/-- 3.1.2.2.1. Polynomials are given as the integers of 2.3.9. -/
def validateBinary (prime : Nat → Bool) (t m f a b xG yG n h : Nat) (ht : Level t) : Bool := Id.run do
  -- 1.
  if hm : binarySize t m ht ∧ m % 2 = 1 then
    have : NeZero m := ⟨by omega⟩
    -- 2.
    if f ∉ Field.reductionPolynomials m then return false
    let r := BitVec.ofNat m f
    -- 3.
    let some a := PolyBasis.read r a | return false
    let some b := PolyBasis.read r b | return false
    let some xG := PolyBasis.read r xG | return false
    let some yG := PolyBasis.read r yG | return false
    -- 4.
    if b = 0 then return false
    -- 5.
    if yG ^ 2 + xG * yG ≠ xG ^ 3 + a * xG ^ 2 + b then return false
    -- 6.
    if hn : n ≠ 0 ∧ prime n then
      have : NeZero n := ⟨hn.1⟩
      -- 7.
      if ¬(h ≤ 2 ^ (t / 8) ∧ h = hasseCofactor (2 ^ m) n) then return false
      -- 8.
      if Curve.mul (K := .binary m inferInstance r hm.2) ⟨a, b⟩ n (some (xG, yG)) ≠ none then return false
      -- 9.
      if (between 1 (100 * m - 1)).any (fun B => 2 ^ B.val % n = 1) ∨ n * h = 2 ^ m then return false
      -- 10.
      return true
  return false

/-- 3.1.3.1: the element `r` of step 8. The seed has `g / 8 = glen` octets. -/
def seedElement (K : Field) (Hash : Hash) {glen : Nat} (S : Vector Byte glen) : Option K.Element := do
  -- 1.
  let m := ceilLog2 K.q
  -- 2.
  let t := 8 * Hash.L
  -- 3.
  let s := (m - 1) / t
  -- 4.
  let k := if K.q % 2 = 0 then m - s * t else m - s * t - 1
  -- 5.
  let s₀ := octetsToInteger S
  let mut sum := 0
  -- 6.
  for j in List.finRange (s + 1) do
    -- 6.1.
    let sⱼ := (s₀ + j.val : Nat) mod 2 ^ (8 * glen)
    -- 6.2.
    let Sⱼ := integerToOctets sⱼ glen sⱼ.isLt
    -- 6.3.
    let Hⱼ ← hash Hash Sⱼ
    -- 6.4.
    let eⱼ := octetsToInteger Hⱼ
    -- 7.
    sum := sum + eⱼ * 2 ^ (t * (s - j))
  let e := sum mod 2 ^ (k + s * t)
  -- 8., 8.1.
  let E := integerToOctets e K.mlen (Nat.lt_of_lt_of_le e.isLt (Nat.pow_le_pow_right (by omega) (by
    have : s * t ≤ m - 1 := Nat.div_mul_le_self ..
    have : m ≤ K.mlen * 8 := le_ceilDiv_mul ..
    have : k ≤ m - s * t := by unfold k; split <;> omega
    omega)))
  -- 8.2.
  octetsToElement K E

/-- 3.1.3.1. -/
def curveSelection (K : Field) (Hash : Hash) {glen : Nat} (S : Vector Byte glen) (a : K.Element) :
    Option K.Element :=
  match K, a with
  -- 9.
  | .binary m h f odd, _ => do
    let r : PolyBasis f ← seedElement (.binary m h f odd) Hash S
    -- 9.1., 9.2.
    if r = 0 then none else some r
  -- 10.
  | .prime p h, (a : GF p) => do
    let r : GF p ← seedElement (.prime p h) Hash S
    -- 10.1.
    if a = 0 then none
    -- 10.2.
    if 4 * r + 27 = 0 then none
    -- 10.3., 10.4.
    if r = 0 then none
    tonelliShanks (a ^ 3 / r)

/-- 3.1.3.2: steps 4 to 14. -/
def pointSelection.from {K : Field} (Hash : Hash) (S : Bytes) (E : Curve K) (h : Nat) (A B : Bytes) (c : Nat) :
    IfEnds (Option K.Point) :=
  -- 4.
  let C := integerToOctets c (1 + c.log2 / 8)
    (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega)))
  -- 5.
  match hash Hash (A ++ B ++ C ++ S) with
  | none => some none
  | some H =>
    -- 6.
    let e := octetsToInteger H
    -- 7.
    let t := e % (2 * K.q)
    -- 8.
    let (u, z) := (t % K.q, t / K.q)
    -- 9.
    match integerToElement K u with
    | none => some none
    | some x =>
      -- 10.
      match recoverY E x (z = 1) with
      -- 11.
      | none => pointSelection.from Hash S E h A B (c + 1)
      -- 12., 13., 14.
      | some y => some (some (E.mul h (some (x, y))))
partial_fixpoint

/-- 3.1.3.2. -/
def pointSelection {K : Field} (Hash : Hash) (S : Bytes) (E : Curve K) (h : Nat) : IfEnds (Option K.Point) :=
  -- 1.
  let A : Bytes := [0x42, 0x61, 0x73, 0x65, 0x20, 0x70, 0x6F, 0x69, 0x6E, 0x74]
  -- 2.
  let B : Bytes := [0x01]
  -- 3.
  pointSelection.from Hash S E h A B 1

/-! ## 3.2 Elliptic curve key pairs -/

/-- 3.2: the integers in the interval [1, n - 1]. -/
abbrev Secret (n : Nat) := {d : Nat // 1 ≤ d ∧ d ≤ n - 1}

namespace Domain
variable (T : Domain)

/-- 3.2.1, where `d` is the integer of step 1. -/
def keyPair (d : Secret T.n) : Secret T.n × T.K.Point :=
  -- 2.
  let Q := T.E.mul d T.G
  -- 3.
  (d, Q)

/-- 3.2.3.1. A valid key is returned with its coordinates as field elements. -/
def partialValidation (Q : Option (Int × Int)) : Option T.K.Affine := do
  -- 1.
  let (x, y) ← Q
  -- 2., 3.
  let Q := (← integerToElement T.K x, ← integerToElement T.K y)
  if ¬T.E.equation Q then none
  -- 4.
  return Q

/-- 3.2.2.1. -/
def validation (Q : Option (Int × Int)) : Option T.K.Affine := do
  -- 1.
  let (x, y) ← Q
  -- 2., 3.
  let Q := (← integerToElement T.K x, ← integerToElement T.K y)
  if ¬T.E.equation Q then none
  -- 4.
  if T.E.mul T.n Q ≠ none then none
  -- 5.
  return Q

/-! ## 3.3, 3.4 Primitives -/

/-- 3.3.1. -/
def diffieHellman (dU : Secret T.n) (QV : T.K.Affine) : Option T.K.Element :=
  -- 1.
  match T.E.mul dU QV with
  -- 2.
  | none => none
  -- 3.
  | some (x, _) => some x

/-- 3.3.2. -/
def cofactorDiffieHellman (dU : Secret T.n) (QV : T.K.Affine) : Option T.K.Element :=
  -- 1.
  match T.E.mul (T.h * dU) QV with
  -- 2.
  | none => none
  -- 3.
  | some (x, _) => some x

/-- 3.4: the integer of steps 2 and 4. -/
def associate (Q : T.K.Affine) : Nat :=
  let half := ceilDiv (ceilLog2 T.n) 2
  -- 2.1., 4.1.
  let x := elementToInteger T.K Q.1
  -- 2.2., 4.2.
  let x' := x % 2 ^ half
  -- 2.3., 4.3.
  x' + 2 ^ half

/-- 3.4. The first public key of `U` is not used, and neither is the `q` of step 1. -/
def MQV (d₁U d₂U : Secret T.n) (Q₂U Q₁V Q₂V : T.K.Affine) : Option T.K.Element :=
  -- 2.
  let Q₂U' := T.associate Q₂U
  -- 3.
  let s := (d₂U + Q₂U' * d₁U) % T.n
  -- 4.
  let Q₂V' := T.associate Q₂V
  -- 5.
  match T.E.mul (T.h * s) (T.E.add Q₂V (T.E.mul Q₂V' Q₁V)) with
  -- 6.
  | none => none
  -- 7.
  | some (x, _) => some x

end Domain

/-! ## 3.6 Key derivation functions -/

/-- 3.6. An absent `SharedInfo` is empty. -/
abbrev KDF := (Z : Bytes) → (keydatalen : Nat) → (SharedInfo : Bytes) → Option (Vector Byte keydatalen)

/-- 3.6.1. -/
def X963KDF (Hash : Hash) : KDF := fun Z keydatalen SharedInfo => do
  have : NeZero Hash.L := ⟨by have := Hash.sizes; omega⟩
  -- 1.
  if ¬Z.length + SharedInfo.length + 4 < hashmaxlen Hash then none
  -- 2.
  if ¬keydatalen < Hash.L * (2 ^ 32 - 1) then none
  -- 3., 4., 4.1., 4.2., 4.3.
  let K ← (Vector.ofFn fun i : Fin (ceilDiv keydatalen Hash.L) => 0x00000001#32 + .ofNat 32 i).mapM fun Counter =>
    hash Hash (Z ++ bytesBE (n := 4) Counter ++ SharedInfo)
  -- 5., 6.
  return first keydatalen K.flatten (by simpa using le_ceilDiv_mul ..)

/-! ## 3.7 MAC schemes -/

/-- 3.7.1. -/
structure MAC where
  mackeylen : Nat
  maclen : Nat
  mac : Vector Bool (8 * mackeylen) → Bits → Option (Vector Bool (8 * maclen))

/-- 3.7: HMAC-Hash-x with `x = 8 * maclen`, and keys as long as the output of the hash function. -/
def HMAC {B L : Nat} (Hash : Fips198.HashFunction B L) (maclen : Nat)
    (h : L ≤ B ∧ maclen ≤ L ∧ 8 * L < 2 ^ B - 8 * B := by decide) : MAC where
  mackeylen := L
  maclen
  mac K M :=
    if hM : M.length < 2 ^ B - 8 * B then
      some (Fips198.truncate (8 * maclen) (Fips198.HMAC bitsMsb @Hash K M))
    else none

def HMAC_SHA_1_160 := HMAC (B := 64) (L := 20) @Fips180.SHA1 20
def HMAC_SHA_1_80 := HMAC (B := 64) (L := 20) @Fips180.SHA1 10
def HMAC_SHA_224_112 := HMAC (B := 64) (L := 28) @Fips180.SHA224 14
def HMAC_SHA_224_224 := HMAC (B := 64) (L := 28) @Fips180.SHA224 28
def HMAC_SHA_256_128 := HMAC (B := 64) (L := 32) @Fips180.SHA256 16
def HMAC_SHA_256_256 := HMAC (B := 64) (L := 32) @Fips180.SHA256 32
def HMAC_SHA_384_192 := HMAC (B := 128) (L := 48) @Fips180.SHA384 24
def HMAC_SHA_384_384 := HMAC (B := 128) (L := 48) @Fips180.SHA384 48
def HMAC_SHA_512_256 := HMAC (B := 128) (L := 64) @Fips180.SHA512 32
def HMAC_SHA_512_512 := HMAC (B := 128) (L := 64) @Fips180.SHA512 64

/-- 3.7, 3.8: AES with keys of `Nk` words, on bits. -/
def AES (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] (K : Vector Bool (8 * (4 * Nk))) :
    Vector Bool 128 → Vector Bool 128 :=
  Rfc3394.AES (Nk := Nk) ((bitsToOctets K).cast (ceilDiv_eight _))
def AES_1 (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] (K : Vector Bool (8 * (4 * Nk))) :
    Vector Bool 128 → Vector Bool 128 :=
  Rfc3394.AES_1 (Nk := Nk) ((bitsToOctets K).cast (ceilDiv_eight _))

/-- 3.7: CMAC-AES-x with `x = 32 * Nk`. -/
def CMAC (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] : MAC where
  mackeylen := 4 * Nk
  maclen := 16
  mac K M := some (Sp80038b.CMAC (AES Nk K) M 128)

def CMAC_AES_128 := CMAC 4
def CMAC_AES_192 := CMAC 6
def CMAC_AES_256 := CMAC 8

/-- 3.7.3. -/
def MAC.tagging (S : MAC) (K : Vector Byte S.mackeylen) (M : Bytes) : Option (Vector Byte S.maclen) := do
  -- 1.
  let (M', K') := (octetsToBits (whole M), octetsToBits K)
  -- 2.
  let D' ← S.mac K' M'
  -- 3., 4.
  return (bitsToOctets D').cast (ceilDiv_eight _)

/-- 3.7.4. -/
def MAC.checking (S : MAC) (K : Vector Byte S.mackeylen) (M D : Bytes) : Bool :=
  -- 1.
  let (M', D', K') := (octetsToBits (whole M), octetsToBits (whole D), octetsToBits K)
  -- 2.
  match S.mac K' M' with
  | none => false
  -- 3.
  | some D'' => D''.toList = D'.toList

/-! ## 3.8 Symmetric encryption schemes -/

/-- 3.8.1. The length of the key may depend on the length `len` of the message or ciphertext. -/
structure ENC where
  isXOR : Bool
  enckeylen : Nat → Nat
  encrypt : {len : Nat} → Vector Bool (8 * enckeylen len) → Vector Bool (8 * len) → Option Bits
  decrypt : {len : Nat} → Vector Bool (8 * enckeylen len) → Vector Bool (8 * len) → Option Bits

/-- 3.8. -/
def XOR : ENC where
  isXOR := true
  enckeylen len := len
  encrypt K M := some (K ^^^ M).toList
  decrypt K C := some (K ^^^ C).toList

/-- 3.8: a mode applied to a string of whole blocks. -/
def onBlocks (b : Nat) [NeZero b] (X : Bits) (f : (n : Nat) → Vector (Vector Bool b) n → Option Bits) : Option Bits :=
  if h : X.length = X.length / b * b then f _ (Sp80038a.segments _ b X h) else none

/-- 3.8: AES in CBC mode. -/
def CBC (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] : ENC where
  isXOR := false
  enckeylen _ := 4 * Nk
  encrypt K M := onBlocks 128 M fun n P =>
    if h : 1 ≤ n then some (Sp80038a.CBC_Encryption (AES Nk K) (zeros 128) P).flatten.toList else none
  decrypt K C := onBlocks 128 C fun n C =>
    if h : 1 ≤ n then some (Sp80038a.CBC_Decryption (AES_1 Nk K) (zeros 128) C).flatten.toList else none

/-- 3.8: the counter blocks for a string of `l` bits. -/
def counterBlocks (l : Nat) (h : 1 ≤ l) : Vector (Vector Bool 128) (Sp80038a.count l 128) :=
  Sp80038a.counters Sp80038a.increment (zeros 128) _ (Sp80038a.count_rest 128 h).2.1

/-- 3.8: AES in CTR mode. -/
def CTR (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] : ENC where
  isXOR := false
  enckeylen _ := 4 * Nk
  encrypt K M :=
    if h : 1 ≤ M.toList.length then
      some (Sp80038a.CTR_Encryption (AES Nk K) (counterBlocks _ h) (.ofBits 128 M h)).toBits.toList
    else none
  decrypt K C :=
    if h : 1 ≤ C.toList.length then
      some (Sp80038a.CTR_Decryption (AES Nk K) (counterBlocks _ h) (.ofBits 128 C h)).toBits.toList
    else none

def AES_128_CBC := CBC 4
def AES_192_CBC := CBC 6
def AES_256_CBC := CBC 8
def AES_128_CTR := CTR 4
def AES_192_CTR := CTR 6
def AES_256_CTR := CTR 8

/-- 3.8.3. -/
def ENC.encryption (S : ENC) (M : Bytes) (K : Vector Byte (S.enckeylen M.length)) : Option Bytes := do
  -- 1.
  let (M', K') := (octetsToBits (whole M), octetsToBits K)
  -- 2.
  let C' ← S.encrypt K' M'
  -- 3., 4.
  return bitsToOctets (whole C')

/-- 3.8.4. -/
def ENC.decryption (S : ENC) (C : Bytes) (K : Vector Byte (S.enckeylen C.length)) : Option Bytes := do
  -- 1.
  let (C', K') := (octetsToBits (whole C), octetsToBits K)
  -- 2.
  let M' ← S.decrypt K' C'
  -- 3., 4.
  return bitsToOctets (whole M')

/-! ## 3.9 Key wrap schemes -/

/-- 3.9.1. -/
structure WRAP where
  wrapkeylen : Nat
  wrap : Vector Bool (8 * wrapkeylen) → Bits → Option Bits
  unwrap : Vector Bool (8 * wrapkeylen) → Bits → Option Bits

/-- 3.9: the AES key wrap algorithm with the AES block cipher. -/
def AESWrap (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] : WRAP where
  wrapkeylen := 4 * Nk
  wrap K C := onBlocks 64 C fun n P =>
    if h : 2 ≤ n ∧ 6 * n < 2 ^ 64 then
      some (Rfc3394.wrap (Nk := Nk) ((bitsToOctets K).cast (ceilDiv_eight _)) Rfc3394.defaultIV P).flatten.toList
    else none
  unwrap K W := onBlocks 64 W fun
    | 0, _ => none
    | n + 1, C =>
      if h : 2 ≤ n ∧ 6 * n < 2 ^ 64 then
        (Rfc3394.unwrap (Nk := Nk) ((bitsToOctets K).cast (ceilDiv_eight _)) Rfc3394.defaultIV C).map (·.flatten.toList)
      else none

/-- 3.9.3. -/
def WRAP.wrapping (S : WRAP) (K : Vector Byte S.wrapkeylen) (C : Bytes) : Option Bytes := do
  -- 1.
  let (C', K') := (octetsToBits (whole C), octetsToBits K)
  -- 2.
  let W' ← S.wrap K' C'
  -- 3., 4.
  return bitsToOctets (whole W')

/-- 3.9.4. -/
def WRAP.unwrapping (S : WRAP) (K : Vector Byte S.wrapkeylen) (W : Bytes) : Option Bytes := do
  -- 1.
  let (W', K') := (octetsToBits (whole W), octetsToBits K)
  -- 2.
  let C' ← S.unwrap K' W'
  -- 3., 4.
  return bitsToOctets (whole C')

/-! ## 3.10 Random number generation -/

/-- 3.10.3: the alternative method, from draw `i` on. -/
def randomNumber (n m : Nat) (B : Nat → Option (Vector Bool m)) (h : 2 ≤ n ∧ ceilLog2 (n - 1) ≤ m) (i : Nat := 0) :
    IfEnds (Option (Secret n)) :=
  match B i with
  | none => some none
  | some B' =>
    let b := natOfBitsMsb B'
    let q := 2 ^ m / (n - 1)
    if b < q * (n - 1) then
      some (some ⟨1 + b % (n - 1), by have := Nat.mod_lt b (show 0 < n - 1 by omega); omega⟩)
    else randomNumber n m B h (i + 1)
partial_fixpoint

/-! ## 4.1 Elliptic curve digital signature algorithm -/

namespace ECDSA
variable (T : Domain) (Hash : Hash)

/-- 4.1.3: steps 4 and 5, which are steps 2 and 3 of 4.1.4. -/
def messageInteger (M : Bytes) : Option Nat := do
  -- 4.
  let H ← hash Hash M
  -- 5., 5.1.
  let H' := octetsToBits H
  -- 5.2.
  let E' : Bits := if h : ceilLog2 T.n ≥ 8 * Hash.L then H' else first (ceilLog2 T.n) H'.toList
  -- 5.3.
  let E := bitsToOctets (whole E')
  -- 5.4.
  return octetsToInteger E

/-- 4.1.3: the `r` of steps 2 and 3. -/
def reduceX (R : T.K.Affine) : GF T.n :=
  -- 2.
  let x' := elementToInteger T.K R.1
  -- 3.
  .ofNat T.n x'

/-- 4.1.3, from the ephemeral key `keys i` on. `criteria` are those of step 3. -/
def sign (dU : Secret T.n) (M : Bytes) (keys : Nat → Secret T.n) (criteria : Nat → Bool := fun _ => true)
    (i : Nat := 0) : IfEnds (Option (Nat × Nat)) :=
  -- 1.
  match T.keyPair (keys i) with
  | (_, none) => sign dU M keys criteria (i + 1)
  | (k, some R) =>
    -- 2., 3.
    let r := reduceX T R
    if r = 0 ∨ ¬criteria r.val then sign dU M keys criteria (i + 1) else
    -- 4., 5.
    match messageInteger T Hash M with
    | none => some none
    | some e =>
      -- 6.
      let s := (GF.ofNat T.n k)⁻¹ * (.ofNat T.n e + r * .ofNat T.n dU)
      if s = 0 then sign dU M keys criteria (i + 1) else
      -- 7.
      some (some (r.val, s.val))
partial_fixpoint

/-- 4.1.4, where `point u₁ u₂` is the `R` of step 5. -/
def verifyWith (point : GF T.n → GF T.n → T.K.Point) (M : Bytes) (r s : Int) : Bool := Id.run do
  -- 1.
  if ¬(1 ≤ r ∧ r ≤ T.n - 1 ∧ 1 ≤ s ∧ s ≤ T.n - 1) then return false
  let (r, s) := (GF.ofNat T.n r.toNat, GF.ofNat T.n s.toNat)
  -- 2., 3.
  let some e := messageInteger T Hash M | return false
  -- 4.
  let (u₁, u₂) := (.ofNat T.n e * s⁻¹, r * s⁻¹)
  -- 5.
  let some R := point u₁ u₂ | return false
  -- 6., 7.
  let v := reduceX T R
  -- 8.
  return v = r

/-- 4.1.4. -/
def verify (QU : T.K.Affine) : Bytes → Int → Int → Bool :=
  verifyWith T Hash fun u₁ u₂ => T.E.add (T.E.mul u₁.val T.G) (T.E.mul u₂.val QU)

/-- 4.1.5. -/
def alternativeVerify (d : Secret T.n) : Bytes → Int → Int → Bool :=
  verifyWith T Hash fun u₁ u₂ => T.E.mul (u₁.val + u₂.val * d) T.G

/-- 4.1.6. `authentic` is the check of step 1.6.2. -/
def recover (authentic : T.K.Point → Bool) (M : Bytes) (r s : Secret T.n) : Option T.K.Point := do
  -- 1.
  for j in List.finRange (T.h + 1) do
    -- 1.1.
    let x := r + j.val * T.n
    -- 1.2.
    if h : x < 2 ^ (8 * T.K.mlen) then
      let X := integerToOctets x T.K.mlen
      -- 1.3.
      let some R := octetsToPoint T.E ([0x02] ++ X.toList) | continue
      -- 1.4.
      if T.E.mul T.n R ≠ none then continue
      -- 1.5.
      let e ← messageInteger T Hash M
      -- 1.6.
      let mut R := R
      for _ in between 1 2 do
        -- 1.6.1.
        let Q := T.E.mul (GF.ofNat T.n r)⁻¹.val (T.E.add (T.E.mul s R) (Curve.neg (T.E.mul e T.G)))
        -- 1.6.2.
        if authentic Q then return Q
        -- 1.6.3.
        R := Curve.neg R
  -- 2.
  none

/-- 4.1.7, from the ephemeral key `keys i` on. `s` is the integer of step 3 and `form` the message of step 4. -/
def selfSign (form : Bytes → Nat → Nat → Bytes) (I : Bytes) (keys : Nat → Secret T.n) (s : Secret T.n)
    (i : Nat := 0) : IfEnds (Option (Secret T.n × T.K.Point × Bytes)) :=
  -- 1.
  match T.keyPair (keys i) with
  | (_, none) => selfSign form I keys s (i + 1)
  | (k, some R) =>
    -- 2.
    let r := reduceX T R
    if h : r.val = 0 then selfSign form I keys s (i + 1) else some do
      -- 3., 4.
      let M := form I r.val s
      -- 6.
      let e ← messageInteger T Hash M
      let d := r⁻¹ * (.ofNat T.n s * .ofNat T.n k - .ofNat T.n e)
      -- 5.
      let Q ← recover T Hash (· = T.E.mul d.val T.G) M ⟨r.val, by have : r.val < T.n := Fin.isLt r; omega⟩ s
      if hd : d.val = 0 then none else return (⟨d.val, by have : d.val < T.n := Fin.isLt d; omega⟩, Q, M)
partial_fixpoint

end ECDSA

/-! ## 5.1 Elliptic curve integrated encryption scheme -/

/-- 5.1.1. -/
structure ECIES where
  KDF : KDF
  MAC : MAC
  ENC : ENC
  cofactor : Bool
  T : Domain
  compression : Bool
  backwards : Bool

/-- 5.1.1, 6.1.1: the primitive that was chosen. -/
def Domain.primitive (T : Domain) (cofactor : Bool) : Secret T.n → T.K.Affine → Option T.K.Element :=
  if cofactor then T.cofactorDiffieHellman else T.diffieHellman

namespace ECIES
variable (S : ECIES)

/-- 5.1.3: step 6, which is step 7 of 5.1.4. -/
def parseKeys {enckeylen mackeylen : Nat} (K : Vector Byte (enckeylen + mackeylen)) :
    Vector Byte enckeylen × Vector Byte mackeylen :=
  if S.ENC.isXOR ∧ ¬S.backwards then (first enckeylen (K.toList.drop mackeylen), first mackeylen K)
  else (first enckeylen K, first mackeylen (K.toList.drop enckeylen))

/-- 5.1.3, with the ephemeral key `k`. -/
def encrypt (QV : S.T.K.Affine) (M SharedInfo₁ SharedInfo₂ : Bytes) (k : Secret S.T.n) :
    Option (Bytes × Bytes × Vector Byte S.MAC.maclen) := do
  -- 1.
  let (k, R) := S.T.keyPair k
  -- 2.
  let R' := pointToOctets S.T.K S.compression R
  -- 3.
  let z ← S.T.primitive S.cofactor k QV
  -- 4.
  let Z := elementToOctets S.T.K z
  -- 5.
  let K ← S.KDF Z (S.ENC.enckeylen M.length + S.MAC.mackeylen) SharedInfo₁
  -- 6.
  let (EK, MK) := S.parseKeys K
  -- 7.
  let EM ← S.ENC.encryption M EK
  -- 8.
  let D ← S.MAC.tagging MK (EM ++ SharedInfo₂)
  -- 9.
  return (R', EM, D)

/-- 5.1.3: the optional form in step 9. -/
def concatenate : Bytes × Bytes × Vector Byte S.MAC.maclen → Bytes
  | (R', EM, D) => R' ++ EM ++ D

/-- 5.1.4: step 1. -/
def parse (C : Bytes) : Option (Bytes × Bytes × Bytes) := do
  let leftmost ← C.head?
  let len ← if leftmost = 0x02 ∨ leftmost = 0x03 then some (S.T.K.mlen + 1)
    else if leftmost = 0x04 then some (2 * S.T.K.mlen + 1) else none
  if h : len + S.MAC.maclen ≤ C.length then
    return (first len C, first (C.length - len - S.MAC.maclen) (C.drop len), C.drop (C.length - S.MAC.maclen))
  else none

/-- 5.1.4, for a triple. -/
def decrypt (dV : Secret S.T.n) (C : Bytes × Bytes × Bytes) (SharedInfo₁ SharedInfo₂ : Bytes) : Option Bytes := do
  let (R', EM, D) := C
  -- 2.
  let R ← octetsToPoint S.T.E R'
  -- 3.
  let R := R.map fun (x, y) => ((elementToInteger S.T.K x : Int), (elementToInteger S.T.K y : Int))
  let R ← if S.cofactor then S.T.partialValidation R else S.T.validation R
  -- 4.
  let z ← S.T.primitive S.cofactor dV R
  -- 5.
  let Z := elementToOctets S.T.K z
  -- 6.
  let K ← S.KDF Z (S.ENC.enckeylen EM.length + S.MAC.mackeylen) SharedInfo₁
  -- 7.
  let (EK, MK) := S.parseKeys K
  -- 8.
  if ¬S.MAC.checking MK (EM ++ SharedInfo₂) D then none
  -- 9., 10.
  S.ENC.decryption EM EK

/-- 5.1.4, for an octet string. -/
def decryptOctets (dV : Secret S.T.n) (C SharedInfo₁ SharedInfo₂ : Bytes) : Option Bytes := do
  -- 1.
  S.decrypt dV (← S.parse C) SharedInfo₁ SharedInfo₂

end ECIES

/-! ## 6 Key agreement schemes -/

/-- 6.1.3. -/
def ECDH.agree (KDF : KDF) (cofactor : Bool) (T : Domain) (dU : Secret T.n) (QV : T.K.Affine)
    (keydatalen : Nat) (SharedInfo : Bytes) : Option (Vector Byte keydatalen) := do
  -- 1.
  let z ← T.primitive cofactor dU QV
  -- 2.
  let Z := elementToOctets T.K z
  -- 3., 4.
  KDF Z keydatalen SharedInfo

/-- 6.2.3. -/
def ECMQV.agree (KDF : KDF) (T : Domain) (d₁U d₂U : Secret T.n) (Q₂U Q₁V Q₂V : T.K.Affine)
    (keydatalen : Nat) (SharedInfo : Bytes) : Option (Vector Byte keydatalen) := do
  -- 1.
  let z ← T.MQV d₁U d₂U Q₂U Q₁V Q₂V
  -- 2.
  let Z := elementToOctets T.K z
  -- 3., 4.
  KDF Z keydatalen SharedInfo

/-! ## 5.2 Wrapped key transport scheme -/

/-- 5.2, where `agree` is the key agreement operation of `U` or of `V`, as a function of `keydatalen`. -/
def WRAP.transport (S : WRAP) (agree : (keydatalen : Nat) → Option (Vector Byte keydatalen)) (C : Bytes) :
    Option Bytes := do
  S.wrapping (← agree S.wrapkeylen) C

def WRAP.receive (S : WRAP) (agree : (keydatalen : Nat) → Option (Vector Byte keydatalen)) (W : Bytes) :
    Option Bytes := do
  S.unwrapping (← agree S.wrapkeylen) W

/-! ## C ASN.1 for elliptic curve cryptography

Each type is given by the value that its components make up. A component of another type is such a value. -/

namespace ASN1
open X690

/-- C.1. -/
def ansi_X9_62 : OID := [1, 2, 840, 10045]
def id_fieldType : OID := ansi_X9_62 ++ [1]
def prime_field : OID := id_fieldType ++ [1]
def characteristic_two_field : OID := id_fieldType ++ [2]
def id_characteristic_two_basis : OID := characteristic_two_field ++ [3]
def gnBasis : OID := id_characteristic_two_basis ++ [1]
def tpBasis : OID := id_characteristic_two_basis ++ [2]
def ppBasis : OID := id_characteristic_two_basis ++ [3]

/-- C.2. -/
def sha_1 : OID := [1, 3, 14, 3, 2, 26]
def id_sha : OID := [2, 16, 840, 1, 101, 3, 4, 2]
def id_sha224 : OID := id_sha ++ [4]
def id_sha256 : OID := id_sha ++ [1]
def id_sha384 : OID := id_sha ++ [2]
def id_sha512 : OID := id_sha ++ [3]

/-- C.3. -/
def id_publicKeyType : OID := ansi_X9_62 ++ [2]
def id_ecPublicKey : OID := id_publicKeyType ++ [1]
def id_ecPublicKeyTypeRestricted : OID := id_publicKeyType ++ [2]
def secg_scheme : OID := [1, 3, 132, 1]
def id_ecPublicKeyTypeSupplemented : OID := secg_scheme ++ [0]

/-- C.5. -/
def id_ecSigType : OID := ansi_X9_62 ++ [4]
def ecdsa_with_SHA1 : OID := id_ecSigType ++ [1]
def ecdsa_with_Recommended : OID := id_ecSigType ++ [2]
def ecdsa_with_Specified : OID := id_ecSigType ++ [3]
def ecdsa_with_Sha224 : OID := id_ecSigType ++ [3, 1]
def ecdsa_with_Sha256 : OID := id_ecSigType ++ [3, 2]
def ecdsa_with_Sha384 : OID := id_ecSigType ++ [3, 3]
def ecdsa_with_Sha512 : OID := id_ecSigType ++ [3, 4]
def x9_63_scheme : OID := [1, 2, 840, 63, 0]
def dhSinglePass_stdDH_sha1kdf : OID := x9_63_scheme ++ [2]
def dhSinglePass_cofactorDH_sha1kdf : OID := x9_63_scheme ++ [3]
def mqvSinglePass_sha1kdf : OID := x9_63_scheme ++ [16]
def mqvFull_sha1kdf : OID := x9_63_scheme ++ [17]
def dhSinglePass_cofactorDH_recommendedKDF : OID := secg_scheme ++ [1]
def dhSinglePass_cofactorDH_specifiedKDF : OID := secg_scheme ++ [2]
def ecdh : OID := secg_scheme ++ [12]
def dhSinglePass_stdDH_sha256kdf_scheme : OID := secg_scheme ++ [11, 1]
def dhSinglePass_stdDH_sha384kdf_scheme : OID := secg_scheme ++ [11, 2]
def dhSinglePass_stdDH_sha224kdf_scheme : OID := secg_scheme ++ [11, 0]
def dhSinglePass_stdDH_sha512kdf_scheme : OID := secg_scheme ++ [11, 3]
def dhSinglePass_cofactorDH_sha256kdf_scheme : OID := secg_scheme ++ [14, 1]
def dhSinglePass_cofactorDH_sha384kdf_scheme : OID := secg_scheme ++ [14, 2]
def dhSinglePass_cofactorDH_sha224kdf_scheme : OID := secg_scheme ++ [14, 0]
def dhSinglePass_cofactorDH_sha512kdf_scheme : OID := secg_scheme ++ [14, 3]
def mqvSinglePass_recommendedKDF : OID := secg_scheme ++ [3]
def mqvSinglePass_specifiedKDF : OID := secg_scheme ++ [4]
def mqvFull_recommendedKDF : OID := secg_scheme ++ [5]
def mqvFull_specifiedKDF : OID := secg_scheme ++ [6]
def ecmqv : OID := secg_scheme ++ [13]
def mqvSinglePass_sha256kdf_scheme : OID := secg_scheme ++ [15, 1]
def mqvSinglePass_sha384kdf_scheme : OID := secg_scheme ++ [15, 2]
def mqvSinglePass_sha224kdf_scheme : OID := secg_scheme ++ [15, 0]
def mqvSinglePass_sha512kdf_scheme : OID := secg_scheme ++ [15, 3]
def mqvFull_sha256kdf_scheme : OID := secg_scheme ++ [16, 1]
def mqvFull_sha384kdf_scheme : OID := secg_scheme ++ [16, 2]
def mqvFull_sha224kdf_scheme : OID := secg_scheme ++ [16, 0]
def mqvFull_sha512kdf_scheme : OID := secg_scheme ++ [16, 3]
def x9_63_kdf : OID := secg_scheme ++ [17, 0]
def nist_concatenation_kdf : OID := secg_scheme ++ [17, 1]
def tls_kdf : OID := secg_scheme ++ [17, 2]
def ikev2_kdf : OID := secg_scheme ++ [17, 3]
def ecies_recommendedParameters : OID := secg_scheme ++ [7]
def ecies_specifiedParameters : OID := secg_scheme ++ [8]
def xor_in_ecies : OID := secg_scheme ++ [18]
def tdes_cbc_in_ecies : OID := secg_scheme ++ [19]
def aes128_cbc_in_ecies : OID := secg_scheme ++ [20, 0]
def aes192_cbc_in_ecies : OID := secg_scheme ++ [20, 1]
def aes256_cbc_in_ecies : OID := secg_scheme ++ [20, 2]
def aes128_ctr_in_ecies : OID := secg_scheme ++ [21, 0]
def aes192_ctr_in_ecies : OID := secg_scheme ++ [21, 1]
def aes256_ctr_in_ecies : OID := secg_scheme ++ [21, 2]
def hmac_full_ecies : OID := secg_scheme ++ [22]
def hmac_half_ecies : OID := secg_scheme ++ [23]
def cmac_aes128_ecies : OID := secg_scheme ++ [24, 0]
def cmac_aes192_ecies : OID := secg_scheme ++ [24, 1]
def cmac_aes256_ecies : OID := secg_scheme ++ [24, 2]
def ecwkt_recommendedParameters : OID := secg_scheme ++ [9]
def ecwkt_specifiedParameters : OID := secg_scheme ++ [10]
def aes128_key_wrap : OID := secg_scheme ++ [25, 0]
def aes192_key_wrap : OID := secg_scheme ++ [25, 1]
def aes256_key_wrap : OID := secg_scheme ++ [25, 2]

/-- C.2: an optional component with the tag `[n]`. -/
def optional (n : Fin 31) (v : Option Value) : List Value := (v.map (.tagged n)).toList

/-- C.1. A polynomial that is neither a trinomial nor a pentanomial has no syntax. -/
def Characteristic_two {m : Nat} (r : BitVec m) : Option Value :=
  match (List.finRange m).filter (r[·]) with
  | [⟨0, _⟩, k] => some (.sequence [.integer m, .oid tpBasis, .integer k])
  | [⟨0, _⟩, k1, k2, k3] => some (.sequence [.integer m, .oid ppBasis, .sequence [.integer k1, .integer k2, .integer k3]])
  | _ => none

def FieldID : Field → Option Value
  | .prime p _ => some (.sequence [.oid prime_field, .integer p])
  | .binary _ _ r _ => do return .sequence [.oid characteristic_two_field, ← Characteristic_two r]

def FieldElement (K : Field) (a : K.Element) : Value := .octetString (elementToOctets K a)

/-- C.3. -/
def AlgorithmIdentifier (algorithm : OID) (parameters : Option Value := none) : Value :=
  .sequence (.oid algorithm :: parameters.toList)

/-- C.2. -/
def Curve {K : Field} (E : Sec1Second.Curve K) (seed : Option Bits) : Value :=
  .sequence ([FieldElement K E.a, FieldElement K E.b] ++ (seed.map .bitString).toList)

def ECPoint (K : Field) (compression : Bool) (P : K.Point) : Value := .octetString (pointToOctets K compression P)

def SpecifiedECDomain (version : Nat) (T : Domain) (compression : Bool) (seed : Option Bits) (cofactor : Bool)
    (hash : Option Value) (_h : version = 1 ∨ (version = 2 ∨ version = 3) ∧ seed.isSome) : Option Value := do
  return .sequence ([.integer version, ← FieldID T.K, Curve T.E seed, ECPoint T.K compression T.G, .integer T.n] ++
    (if cofactor then [.integer T.h] else []) ++ hash.toList)

inductive ECDomainParameters where
  | specified (domain : Value)
  | named (id : OID)
  | implicitCA

def ECDomainParameters.value : ECDomainParameters → Value
  | specified domain => domain
  | named id => .oid id
  | implicitCA => .null

/-- C.3: the bit string that stands for a public key. -/
def subjectPublicKey (K : Field) (compression : Bool) (Q : K.Point) : Value :=
  .bitString (octetsToBits (whole (pointToOctets K compression Q)))

def SubjectPublicKeyInfo (algorithm : OID) (parameters : Value) (K : Field) (compression : Bool) (Q : K.Point) :
    Value :=
  .sequence [AlgorithmIdentifier algorithm parameters, subjectPublicKey K compression Q]

def ECPKRestrictions (ecDomain : ECDomainParameters) (eccAlgorithms : List Value) : Value :=
  .sequence [ecDomain.value, .sequence eccAlgorithms]

inductive ECCSupplements where
  | namedMultiples (multiples : OID) (points : List Value)
  | specifiedMultiples (multiples : List (Int × Value))

def ECCSupplements.value : ECCSupplements → Value
  | namedMultiples multiples points => .tagged 0 (.sequence [.oid multiples, .sequence points])
  | specifiedMultiples multiples =>
    .tagged 1 (.sequence (multiples.map fun (multiple, point) => .sequence [.integer multiple, point]))

def ECPKSupplements (ecDomain : ECDomainParameters) (eccAlgorithms : List Value) (eccSupplements : ECCSupplements) :
    Value :=
  .sequence [ecDomain.value, .sequence eccAlgorithms, eccSupplements.value]

/-- C.4. -/
def ECPrivateKey (n : Nat) (d : Secret n) (parameters : Option ECDomainParameters) (publicKey : Option Value) : Value :=
  let privateKey := integerToOctets d (ceilDiv (ceilLog2 n) 8) (by
    have := d.2; have := le_two_pow_ceilLog2 n
    have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.mul_comm 8 _ ▸ le_ceilDiv_mul (ceilLog2 n) 8)
    omega)
  .sequence ([.integer 1, .octetString privateKey] ++ optional 0 (parameters.map (·.value)) ++ optional 1 publicKey)

/-- C.5. -/
def ECIESParameters (kdf sym mac : Option Value) : Value :=
  .sequence (optional 0 kdf ++ optional 1 sym ++ optional 2 mac)

def ECWKTParameters (kdf wrap : Option Value) : Value := .sequence (optional 0 kdf ++ optional 1 wrap)

def ECDSA_Sig_Value (r s : Int) (a : Option Int := none) (y : Option Value := none) : Value :=
  .sequence ([.integer r, .integer s] ++ (a.map .integer).toList ++ y.toList)

def ECDSA_Full_R (r : Value) (s : Int) : Value := .sequence [r, .integer s]

inductive ECDSA_Signature where
  | two_ints_plus (v : Value)
  | point_int (v : Value)

def ECDSA_Signature.value : ECDSA_Signature → Value
  | two_ints_plus v => v
  | point_int v => .tagged 0 v

def ECIES_Ciphertext_Value (ephemeralPublicKey symmetricCiphertext macTag : Bytes) : Value :=
  .sequence [.octetString ephemeralPublicKey, .octetString symmetricCiphertext, .octetString macTag]

/-- C.6. -/
def ASN1SharedInfo (keyInfo : Value) (entityUInfo entityVInfo suppPubInfo suppPrivInfo : Option Bytes) : Value :=
  .sequence ([keyInfo] ++ optional 0 (entityUInfo.map .octetString) ++ optional 1 (entityVInfo.map .octetString) ++
    optional 2 (suppPubInfo.map .octetString) ++ optional 3 (suppPrivInfo.map .octetString))

/-- C.7. -/
inductive SEC1_PDU where
  | privateKey (v : Value)
  | spki (v : Value)
  | ecdsa (v : Value)
  | ecies (v : Value)
  | sharedinfo (v : Value)

def SEC1_PDU.value : SEC1_PDU → Value
  | privateKey v => .tagged 0 v
  | spki v => .tagged 1 v
  | ecdsa v => .tagged 2 v
  | ecies v => .tagged 3 v
  | sharedinfo v => .tagged 4 v

end ASN1
end Standards.Sec1Second
