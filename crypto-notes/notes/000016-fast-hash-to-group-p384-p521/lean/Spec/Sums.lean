import Spec.FourthRoot

/-! # Sums of two maps

The total branch of DERIVE with its inverse, Icart's map, their sum by one sixth root, and the fourth-root map for
every p ≡ 3 mod 4, as in writeup/design-space.md. -/
namespace HashToGroup
open Standards
open Rfc9380 (CMOV)
open FourthRoot (ADD B BINV K SQRT2)

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

/-- The total branch: lines 3 to 5 of DERIVE when good is false. -/
def TOTAL (t : GF p) : Triple p :=
  let W := t ^ 2
  let x := X0 E + ETA E * W
  let (sq, y) := SQRT (g E x)
  (CMOV ((X1 E * W - ETA E) * t) x sq, CNEG y (sq && odd t), CMOV (W * t) 1 sq)

/-- The preimage of (x, y) under the total branch that comes from the source c, for p ≡ 7 mod 8. -/
def SOURCE : GF p × GF p → Bool → Option (GF p)
  | (x, y), c =>
    let W := if c then ETA E / (X1 E - x) else (x - X0 E) / ETA E
    let (sq, r) := SQRT W
    let t := if c then CNEG r (!IS_SQUARE (y * r)) else CNEG r (odd r != !IS_SQUARE y)
    if sq ∧ (W ≠ 0 ∨ IS_SQUARE y) then some t else none

/-- One try of the inverse of the total branch plus f, with an input of f and a source as coins. -/
def TRYSUM {α : Type} (f : α → Option (GF p × GF p)) (P : Option (GF p × GF p)) : α × Bool → Option (GF p × α)
  | (j, c) => do
    let Q ← E.add P (Weierstrass.neg (f j))
    let t ← SOURCE E Q c
    return (t, j)

/-- Icart's map, for p ≡ 2 mod 3. -/
def ICART (u : GF p) : Option (GF p × GF p) :=
  let v := (3 * E.a - u ^ 4) / (6 * u)
  let x := (v ^ 2 - E.b - u ^ 6 / 27) ^ ((2 * p - 1) / 3) + u ^ 2 / 3
  if u = 0 then none else some (x, u * x + v)

namespace SixthRoot

/-- The two points, for p ≡ 11 mod 12. -/
def points : GF p × GF p → Triple p × Triple p
  | (t, u) =>
    let t := CMOV t 1 (t = 0)                         -- 1
    let T := t ^ 2
    let A := 2 * t * (1 - 4 * E.b * T + 18 * T ^ 2 - 27 * T ^ 4)
    let U := u ^ 2                                    -- 2
    let x := X0 E + ETA E * U
    let k := A * g E x
    let l := A * k
    let c := k ^ 2 * l
    let z := c ^ ((p + 1) / 12)                       -- 3
    let y := z ^ 3
    let sq : Bool := y ^ 2 = c
    let r := CNEG (z ^ 2) (!sq)
    let i := t * k                                    -- 4
    let w := 3 * T * i
    let f := l * CMOV (-u) 1 sq                       -- 5
    ((r + 2 * w, 3 * t * (r + w) - k, 2 * i),
      (f * CMOV (X1 E * U - ETA E) x sq, CNEG y (sq && odd u), f * CMOV U 1 sq))

def MAP (tu : GF p × GF p) : Triple p :=
  let (P1, P2) := points E tu
  ADD E P1 P2                                         -- 6

end SixthRoot

/-! The fourth-root map with any primitive ROOT, which returns (z, r), and with the sign σ of p. -/
namespace FourthRoot.AnyPrime

/-- What the map asks of its primitive. -/
def IsRoot (ROOT : GF p → GF p → GF p × GF p) : Prop :=
  ∀ s q, s ≠ 0 → q ≠ 0 → ((ROOT s q).1 ^ 2 = s ∨ (ROOT s q).1 ^ 2 = -s) ∧ (ROOT s q).2 ^ 2 * q = (ROOT s q).1

/-- The primitive as one power, with exponent k − 1. -/
def POWER (k : Nat) (s q : GF p) : GF p × GF p :=
  let rho := (s * q ^ 2) ^ (k - 1)
  let r := rho * s * q
  (r ^ 2 * q, r)

def σ : GF p := if p % 8 = 7 then 1 else -1

variable (ROOT : GF p → GF p → GF p × GF p)

def points : GF p × GF p → Triple p × Triple p
  | (u, v) =>
    let v := CMOV v 1 (v = 0)                         -- 1
    let x := X0 E + ETA E * u ^ 2                     -- 2
    let s := g E x * v ^ 2
    let l := 1 - s                                    -- 3
    let n := l ^ 2 + 16 * s
    let k := K E * s * l
    let q := B E * (n ^ 3 + k * l ^ 3)
    let (z, r) := ROOT s q                            -- 4
    let sq : Bool := z ^ 2 = s
    let r := CNEG r (odd u)
    let x := CMOV (X1 E * u ^ 2 - ETA E) x sq         -- 5
    let j := CMOV u 1 sq
    let m := CMOV (l + 4 * σ * z) 1 sq                -- 6
    let k := CMOV k 0 sq
    let e := CMOV (SQRT2 * (1 - σ * z)) (1 + z) sq * m
    let f := r * e
    ((x * j * v, z, j ^ 3 * v), ((n * m ^ 2 + k * l) * f, m ^ 3 - k, BINV E * z * e ^ 2 * f))  -- 7

def MAP (uv : GF p × GF p) : Triple p :=
  let (P1, P2) := points E ROOT uv
  ADD E P1 P2                                         -- 8

end FourthRoot.AnyPrime
end HashToGroup
