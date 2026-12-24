import Spec.Inverse

/-! # The fourth-root map

Section 7 of writeup/spec.md, in the same names and line by line. -/
namespace HashToGroup.FourthRoot
open Standards
open Rfc9380 (CMOV)

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

def B : GF p := E.b / 12
def BINV : GF p := 1 / B E
def K : GF p := -432 / E.b ^ 2
def SQRT2 : GF p := 2 ^ ((p + 1) / 4)

/-- The result is (sq, z, r). -/
def ROOT (s q : GF p) : Bool × GF p × GF p :=
  let rho := (s * q ^ 2) ^ ((p - 7) / 8)
  let r := rho * s * q
  let z := r ^ 2 * q
  (z ^ 2 = s, z, r)

/-- Lines 3, 4, 6 and 7, which the map and its inverse share. The result is (sq, z, P2). -/
def second (s : GF p) (sign : Bool) : Bool × GF p × Triple p :=
  let l := 1 - s                                -- 3
  let n := l ^ 2 + 16 * s
  let k := K E * s * l
  let q := B E * (n ^ 3 + k * l ^ 3)
  let (sq, z, r) := ROOT s q                    -- 4
  let r := CNEG r sign
  let m := CMOV (l + 4 * z) 1 sq                -- 6
  let k := CMOV k 0 sq
  let e := CMOV (SQRT2 * (1 - z)) (1 + z) sq * m
  let f := r * e
  (sq, z, ((n * m ^ 2 + k * l) * f, m ^ 3 - k, BINV E * z * e ^ 2 * f))  -- 7

/-- Lines 1 to 7. The result is (P1, P2). -/
def points : GF p × GF p → Triple p × Triple p
  | (u, v) =>
    let v := CMOV v 1 (v = 0)                   -- 1
    let x := X0 E + ETA E * u ^ 2               -- 2
    let s := g E x * v ^ 2
    let (sq, z, P2) := second E s (odd u)       -- 3, 4, 6, 7
    let x := CMOV (X1 E * u ^ 2 - ETA E) x sq   -- 5
    let j := CMOV u 1 sq
    ((x * j * v, z, j ^ 3 * v), P2)

/-- The complete addition of Renes, Costello and Batina for a = −3. -/
def ADD : Triple p → Triple p → Triple p
  | (X₁, Y₁, Z₁), (X₂, Y₂, Z₂) =>
    let (xx, yy, zz) := (X₁ * X₂, Y₁ * Y₂, Z₁ * Z₂)
    let xy := (X₁ + Y₁) * (X₂ + Y₂) - xx - yy
    let yz := (Y₁ + Z₁) * (Y₂ + Z₂) - yy - zz
    let xz := (X₁ + Z₁) * (X₂ + Z₂) - xx - zz
    let u := 3 * (xz - E.b * zz)
    let v := 3 * (E.b * xz - 3 * zz - xx)
    let w := 3 * (xx - zz)
    (xy * (yy + u) - yz * v, (yy + u) * (yy - u) + w * v, yz * (yy - u) + xy * w)

def MAP (uv : GF p × GF p) : Triple p :=
  let (P1, P2) := points E uv
  ADD E P1 P2                                   -- 8

/-- The map on bytes: u and v are the two reduced halves. -/
def DERIVE (L : Nat) (bytes : Vector Byte (2 * L)) : Triple p := MAP E (halves L bytes)

/-- One try of the inverse, with the coins s and a bit. The result is (u, v). -/
def TRY (P : Option (GF p × GF p)) : GF p × Bool → Option (GF p × GF p)
  | (s, bit) => do
    guard (s ≠ 0)
    let (sq, z, P2) := second E s bit
    let (x, y) ← E.add P (Weierstrass.neg (affine P2))
    let U := if sq then (x - X0 E) / ETA E else ETA E / (X1 E - x)
    let (square, r) := SQRT U
    guard (square ∧ ¬(U = 0 ∧ bit))
    let u := CNEG r (odd r != bit)
    return (u, if sq then z / y else z / (y * u ^ 3))

/-- The inverse with at most k tries. -/
def INVERT (L k : Nat) (P : Option (GF p × GF p)) : Coins p L k (GF p × Bool) → Option (Vector Byte (2 * L)) :=
  retry L k (TRY E P)

/-- The inverse with bits as coins: each s is read from L bytes as a half is. -/
def INVERT_BYTES (L k : Nat) (P : Option (GF p × GF p)) (coins : Coins p L k (Vector Byte L × Bool)) :
    Option (Vector Byte (2 * L)) :=
  INVERT E L k P (fun i => (half (coins.1 i).1.toList, (coins.1 i).2), coins.2)

end HashToGroup.FourthRoot
