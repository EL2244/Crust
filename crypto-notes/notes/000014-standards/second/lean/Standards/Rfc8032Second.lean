import Standards.Fips180.Fast
import Standards.Fips202.Fast
import Standards.Rfc7748

/-!
# RFC 8032, Edwards-Curve Digital Signature Algorithm (January 2017), second text

With the verified erratum 5519. `[n]X` is `E.mul n X`, and `||` is `++`.
-/
namespace Standards.Rfc8032Second

/-! ## 2 Notation and conventions -/

/-- 2: a string in ASCII. -/
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 8 c.toNat

/-- 2. -/
def SHAKE256 (x : Bytes) (y : Nat) : Vector Byte y := bytesOfBitsLsb (Fips202.SHAKE256 (bitsOfBytesLsb x) (8 * y))

/-- 2: `dom2` for Ed25519ctx and Ed25519ph. Ed25519 puts the blank string in its place. -/
def dom2 (x : Byte) (y : Bytes) (h : y.length ≤ 255 := by bound) : Vector Byte (34 + y.length) :=
  (first 32 (ascii "SigEd25519 no Ed25519 collisions") (by decide) ++ #v[x, .ofNatLT y.length (by omega)] ++
    first y.length y)

/-- 2. -/
def dom4 (x : Byte) (y : Bytes) (h : y.length ≤ 255 := by bound) : Bytes :=
  ascii "SigEd448" ++ [x, .ofNatLT y.length (by omega)] ++ y

/-- 5.1.7, 5.2.7: the two group equations that a verifier may check. -/
inductive Equation
  | withCofactor
  | withoutCofactor

/-! ## 5.1 Ed25519ph, Ed25519ctx and Ed25519 -/
namespace Ed25519

/-- Table 1. -/
abbrev p : Nat := Rfc7748.p25519
abbrev F := GF p
abbrev E : Edwards F := Rfc7748.edwards25519
abbrev d : F := E.d
abbrev B : F × F := Rfc7748.edwards25519.P
abbrev L : Nat := Rfc7748.edwards25519.order
def SHA512 (x : Bytes) (h : x.length < 2 ^ 125 := by bound) : Vector Byte 64 := Fips180.SHA512.bytes x h

instance : NeZero L := ⟨by decide +kernel⟩

/-- 5.1.1. -/
def sqrt (a : F) : Option F :=
  let x := a ^ ((p + 3) / 8)
  if x ^ 2 = a then some x
  else if x ^ 2 = -a then some (2 ^ ((p - 1) / 4) * x)
  else none

/-- 5.1.2. -/
def encode : F × F → Vector Byte 32
  | (x, y) =>
    let s := y.bytesLE 32
    s.set 31 (s[31] ||| if x.val % 2 = 1 then 0x80 else 0x00)

/-- 5.1.3. -/
def decode (s : Vector Byte 32) : Option (F × F) := do
  -- 1.
  let n := natOfBytesLE s
  let x_0 := n / 2 ^ 255
  let y ← GF.ofNat? p (n % 2 ^ 255)
  -- 2.
  let u := y ^ 2 - 1
  let v := d * y ^ 2 + 1
  let x := u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)
  -- 3.
  let x ← if v * x ^ 2 = u then some x
    else if v * x ^ 2 = -u then some (x * 2 ^ ((p - 1) / 4))
    else none
  -- 4.
  if x = 0 ∧ x_0 = 1 then none
  else if x_0 ≠ x.val % 2 then some (-x, y)
  else some (x, y)

/-- 5.1.4. -/
def add : Extended F → Extended F → Extended F
  | ⟨X1, Y1, Z1, T1⟩, ⟨X2, Y2, Z2, T2⟩ =>
    let A := (Y1 - X1) * (Y2 - X2)
    let B := (Y1 + X1) * (Y2 + X2)
    let C := T1 * 2 * d * T2
    let D := Z1 * 2 * Z2
    let E := B - A
    let F := D - C
    let G := D + C
    let H := B + A
    { x := E * F, y := G * H, t := E * H, z := F * G }

def double : Extended F → Extended F
  | ⟨X1, Y1, Z1, _⟩ =>
    let A := X1 ^ 2
    let B := Y1 ^ 2
    let C := 2 * Z1 ^ 2
    let H := A + B
    let E := H - (X1 + Y1) ^ 2
    let G := A - B
    let F := C + G
    { x := E * F, y := G * H, t := E * H, z := F * G }

/-- 5.1.5: the secret scalar, from the digest `h` of step 1. -/
def secretScalar (h : Vector Byte 64) : Nat := Id.run do
  let mut buffer := first 32 h.toList
  -- 2.
  buffer := buffer.set 0 (buffer[0] &&& 0b11111000)
  buffer := buffer.set 31 (buffer[31] &&& 0b01111111)
  buffer := buffer.set 31 (buffer[31] ||| 0b01000000)
  -- 3.
  return natOfBytesLE buffer

/-- 5.1.5. -/
def publicKey (privateKey : Vector Byte 32) : Vector Byte 32 :=
  -- 1.
  let h := SHA512 privateKey
  let s := secretScalar h
  -- 4.
  encode (E.mul s B)

/-- 5.1.6, for the strings `dom2(F, C)` and `PH(M)`. -/
def pureSign (dom : Bytes) (privateKey : Vector Byte 32) (PHM : Bytes)
    (_ : dom.length + 64 + PHM.length < 2 ^ 125 := by bound) : Vector Byte 64 :=
  -- 1.
  let h := SHA512 privateKey
  let s := secretScalar h
  let A := publicKey privateKey
  let «prefix» := block 32 h.toList ⟨1, by simp⟩
  -- 2.
  let r := natOfBytesLE (SHA512 (dom ++ «prefix» ++ PHM))
  -- 3.
  let r := r % L
  let R := encode (E.mul r B)
  -- 4.
  let k := natOfBytesLE (SHA512 (dom ++ R ++ A ++ PHM))
  -- 5.
  let k := k % L
  let S : GF L := (r + k * s) mod L
  -- 6.
  R ++ S.bytesLE 32

/-- 5.1.7, for the strings `dom2(F, C)` and `PH(M)`. -/
def pureVerify (equation : Equation) (dom : Bytes) (A : Vector Byte 32) (PHM : Bytes) (signature : Vector Byte 64)
    (_ : dom.length + 64 + PHM.length < 2 ^ 125 := by bound) : Bool := Id.run do
  -- 1.
  let R := block 32 signature.toList ⟨0, by simp⟩
  let some R' := decode R | return false
  let S := natOfBytesLE (block 32 signature.toList ⟨1, by simp⟩)
  unless S < L do return false
  let some A' := decode A | return false
  -- 2.
  let k := natOfBytesLE (SHA512 (dom ++ R ++ A ++ PHM))
  -- 3.
  match equation with
  | .withCofactor => return E.mul 8 (E.mul S B) = E.add (E.mul 8 R') (E.mul 8 (E.mul k A'))
  | .withoutCofactor => return E.mul S B = E.add R' (E.mul k A')

/-- 5.1: Ed25519. -/
def sign (privateKey : Vector Byte 32) (M : Bytes) (_ : 64 + M.length < 2 ^ 125 := by bound) :=
  pureSign [] privateKey M
def verify (equation : Equation) (A : Vector Byte 32) (M : Bytes) (signature : Vector Byte 64)
    (_ : 64 + M.length < 2 ^ 125 := by bound) :=
  pureVerify equation [] A M signature

end Ed25519

/-- 5.1: Ed25519ctx. -/
def Ed25519ctx.sign (privateKey : Vector Byte 32) (M C : Bytes)
    (_ : C.length ≤ 255 ∧ 98 + C.length + M.length < 2 ^ 125 := by bound) :=
  Ed25519.pureSign (dom2 0 C) privateKey M
def Ed25519ctx.verify (equation : Equation) (A : Vector Byte 32) (M : Bytes) (signature : Vector Byte 64) (C : Bytes)
    (_ : C.length ≤ 255 ∧ 98 + C.length + M.length < 2 ^ 125 := by bound) :=
  Ed25519.pureVerify equation (dom2 0 C) A M signature

/-- 5.1: Ed25519ph. -/
def Ed25519ph.sign (privateKey : Vector Byte 32) (M : Bytes) (C : Bytes := [])
    (_ : C.length ≤ 255 ∧ M.length < 2 ^ 125 := by bound) :=
  Ed25519.pureSign (dom2 1 C) privateKey (Ed25519.SHA512 M)
def Ed25519ph.verify (equation : Equation) (A : Vector Byte 32) (M : Bytes) (signature : Vector Byte 64)
    (C : Bytes := []) (_ : C.length ≤ 255 ∧ M.length < 2 ^ 125 := by bound) :=
  Ed25519.pureVerify equation (dom2 1 C) A (Ed25519.SHA512 M) signature

/-! ## 5.2 Ed448ph and Ed448 -/
namespace Ed448

/-- Table 2. -/
abbrev p : Nat := Rfc7748.p448
abbrev F := GF p
abbrev E : Edwards F := Rfc7748.edwards448
abbrev d : F := E.d
abbrev B : F × F := Rfc7748.edwards448.P
abbrev L : Nat := Rfc7748.edwards448.order

instance : NeZero L := ⟨by decide +kernel⟩

/-- 5.2.1. -/
def sqrt (a : F) : Option F :=
  let x := a ^ ((p + 1) / 4)
  if x ^ 2 = a then some x else none

/-- 5.2.2. -/
def encode : F × F → Vector Byte 57
  | (x, y) =>
    let s := y.bytesLE 57
    s.set 56 (s[56] ||| if x.val % 2 = 1 then 0x80 else 0x00)

set_option exponentiation.threshold 455 in
/-- 5.2.3. -/
def decode (s : Vector Byte 57) : Option (F × F) := do
  -- 1.
  let n := natOfBytesLE s
  let x_0 := n / 2 ^ 455
  let y ← GF.ofNat? p (n % 2 ^ 455)
  -- 2.
  let u := y ^ 2 - 1
  let v := d * y ^ 2 - 1
  let x := u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4)
  -- 3.
  unless v * x ^ 2 = u do none
  -- 4.
  if x = 0 ∧ x_0 = 1 then none
  else if x_0 ≠ x.val % 2 then some (-x, y)
  else some (x, y)

/-- 5.2.4: projective coordinates. -/
abbrev Projective := F × F × F

/-- 5.2.4. -/
def add : Projective → Projective → Projective
  | (X1, Y1, Z1), (X2, Y2, Z2) =>
    let A := Z1 * Z2
    let B := A ^ 2
    let C := X1 * X2
    let D := Y1 * Y2
    let E := d * C * D
    let F := B - E
    let G := B + E
    let H := (X1 + Y1) * (X2 + Y2)
    (A * F * (H - C - D), A * G * (D - C), F * G)

def double : Projective → Projective
  | (X1, Y1, Z1) =>
    let B := (X1 + Y1) ^ 2
    let C := X1 ^ 2
    let D := Y1 ^ 2
    let E := C + D
    let H := Z1 ^ 2
    let J := E - 2 * H
    ((B - E) * J, E * (C - D), E * J)

/-- 5.2.5: the secret scalar, from the digest `h` of step 1. -/
def secretScalar (h : Vector Byte 114) : Nat := Id.run do
  let mut buffer := first 57 h.toList
  -- 2.
  buffer := buffer.set 0 (buffer[0] &&& 0b11111100)
  buffer := buffer.set 56 0x00
  buffer := buffer.set 55 (buffer[55] ||| 0b10000000)
  -- 3.
  return natOfBytesLE buffer

/-- 5.2.5. -/
def publicKey (privateKey : Vector Byte 57) : Vector Byte 57 :=
  -- 1.
  let h := SHAKE256 privateKey 114
  let s := secretScalar h
  -- 4.
  encode (E.mul s B)

/-- 5.2.6, for the strings `dom4(F, C)` and `PH(M)`. -/
def pureSign (dom : Bytes) (privateKey : Vector Byte 57) (PHM : Bytes) : Vector Byte 114 :=
  -- 1.
  let h := SHAKE256 privateKey 114
  let s := secretScalar h
  let A := publicKey privateKey
  let «prefix» := block 57 h.toList ⟨1, by simp⟩
  -- 2.
  let r := natOfBytesLE (SHAKE256 (dom ++ «prefix» ++ PHM) 114)
  -- 3.
  let r := r % L
  let R := encode (E.mul r B)
  -- 4.
  let k := natOfBytesLE (SHAKE256 (dom ++ R ++ A ++ PHM) 114)
  -- 5.
  let k := k % L
  let S : GF L := (r + k * s) mod L
  -- 6.
  R ++ S.bytesLE 57

/-- 5.2.7, for the strings `dom4(F, C)` and `PH(M)`. -/
def pureVerify (equation : Equation) (dom : Bytes) (A : Vector Byte 57) (PHM : Bytes)
    (signature : Vector Byte 114) : Bool := Id.run do
  -- 1.
  let R := block 57 signature.toList ⟨0, by simp⟩
  let some R' := decode R | return false
  let S := natOfBytesLE (block 57 signature.toList ⟨1, by simp⟩)
  unless S < L do return false
  let some A' := decode A | return false
  -- 2.
  let k := natOfBytesLE (SHAKE256 (dom ++ R ++ A ++ PHM) 114)
  -- 3.
  match equation with
  | .withCofactor => return E.mul 4 (E.mul S B) = E.add (E.mul 4 R') (E.mul 4 (E.mul k A'))
  | .withoutCofactor => return E.mul S B = E.add R' (E.mul k A')

/-- 5.2: Ed448. -/
def sign (privateKey : Vector Byte 57) (M : Bytes) (C : Bytes := []) (_ : C.length ≤ 255 := by bound) :=
  pureSign (dom4 0 C) privateKey M
def verify (equation : Equation) (A : Vector Byte 57) (M : Bytes) (signature : Vector Byte 114)
    (C : Bytes := []) (_ : C.length ≤ 255 := by bound) :=
  pureVerify equation (dom4 0 C) A M signature

end Ed448

/-- 5.2: Ed448ph. -/
def Ed448ph.sign (privateKey : Vector Byte 57) (M : Bytes) (C : Bytes := []) (_ : C.length ≤ 255 := by bound) :=
  Ed448.pureSign (dom4 1 C) privateKey (SHAKE256 M 64)
def Ed448ph.verify (equation : Equation) (A : Vector Byte 57) (M : Bytes) (signature : Vector Byte 114)
    (C : Bytes := []) (_ : C.length ≤ 255 := by bound) :=
  Ed448.pureVerify equation (dom4 1 C) A (SHAKE256 M 64) signature

end Standards.Rfc8032Second
