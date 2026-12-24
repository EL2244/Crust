import Spec.Sums

/-! # The maps that DERIVE is compared with

code/reference/baselines.py, in the same names. The maps of RFC 9380 themselves are those of note 000014. -/
namespace HashToGroup.Baseline
open Standards
open Rfc9380 (CMOV map_to_curve_simple_swu polynomial)

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

/-! ## RFC 9380 -/
section
variable (sqrt : GF p → GF p) (Z : GF p)

def sswu (u : GF p) : Option (GF p × GF p) := some (map_to_curve_simple_swu sqrt E.a E.b Z u)

def sswuTwice (u0 u1 : GF p) : Option (GF p × GF p) := E.add (sswu E sqrt Z u0) (sswu E sqrt Z u1)

/-- The abscissas x1 and x2 of section 6.6.2. -/
def sswuCandidates (u : GF p) : List (GF p) :=
  let d := Z ^ 2 * u ^ 4 + Z * u ^ 2
  let x1 := if d = 0 then E.b / (-3 * Z) else E.b * (d + 1) / (3 * d)
  [x1, Z * u ^ 2 * x1]

/-- Another function: the identity if the two elements have a candidate in common, chosen or not. -/
def sswuTwiceAlmost (u0 u1 : GF p) : Option (GF p × GF p) :=
  if ∃ x ∈ sswuCandidates E Z u0, x ∈ sswuCandidates E Z u1 then none else sswuTwice E sqrt Z u0 u1

end

/-! ## The total branch -/

def totalTwice (t0 t1 : GF p) : Option (GF p × GF p) := E.add (affine (TOTAL E t0)) (affine (TOTAL E t1))

/-! ## Two symbols and a root -/

/-- The first of three fractions (N, D) whose radicand is a square. The third is not tested. -/
def firstSquare (radicand : GF p × GF p → GF p) (a b c : GF p × GF p) : GF p × GF p :=
  if IS_SQUARE (radicand a) then a else if IS_SQUARE (radicand b) then b else c

/-- The first of three candidates N / D that is an abscissa; the identity where its denominator vanishes. -/
def twoSymbols (m s : GF p) : Option (GF p × GF p) :=
  let (d, n) := (1 + 3 * m ^ 2, 1 - 3 * m ^ 2)
  let H := 2 * d * n * (4 * n ^ 2 - 3 * d ^ 2) + E.b * d ^ 4      -- d⁴ g(2n / d)
  let (plus, minus, e) := (s ^ 2 + H, s ^ 2 - H, 144 * m ^ 2 * s ^ 2)
  let radicand := fun (N, D) => D * N * (N ^ 2 - 3 * D ^ 2) + E.b * D ^ 4
  let (N, D) := firstSquare radicand (2 * d * n * e + plus ^ 2, d ^ 2 * e)
    (-6 * m * minus - n * plus, d * plus) (6 * m * minus - n * plus, d * plus)
  affine (D * N, CNEG (SQRT (radicand (N, D))).2 (odd s), D ^ 2)

/-! ## SwiftEC -/

/-- A curve y² = x³ + a x + b, polynomials X and Y, and the map x + M/K + N/K² with K monic. -/
structure Swift (p : Nat) where
  (a b X0 X1 X2 Y0 Y1 K0 K1 M0 M1 N0 N1 : GF p)

namespace Swift
variable (c : Swift p) (x : GF p)

def g : GF p := x ^ 3 + c.a * x + c.b
def X : GF p := polynomial [c.X0, c.X1, c.X2] x
def Y : GF p := polynomial [c.Y0, c.Y1] x
def K : GF p := polynomial [c.K0, c.K1, 1] x
def M : GF p := polynomial [c.M0, c.M1] x
def N : GF p := polynomial [c.N0, c.N1] x
/-- The map over K², and its derivative over K³. -/
def image : GF p := x * c.K x ^ 2 + c.M x * c.K x + c.N x
def derivative : GF p := c.K x ^ 3 + (c.M1 * c.K x + c.N1) * c.K x - (c.K1 + 2 * x) * (c.M x * c.K x + 2 * c.N x)

/-- (X(u), Y(u)) is a point of the conic, the map goes to y² = x³ − 3 · 5⁴ x + 5⁶ b, and its poles are not abscissas. -/
structure Valid : Prop where
  conic : ∀ u, c.X u ^ 2 + (3 * u ^ 2 + 4 * c.a) * c.Y u ^ 2 = -c.g u
  isogeny : ∀ x, c.g x * c.derivative x ^ 2 = c.image x ^ 3 - 3 * 5 ^ 4 * c.image x * c.K x ^ 4 + 5 ^ 6 * E.b * c.K x ^ 6
  poles : ∀ x, c.K x = 0 → ¬IS_SQUARE (c.g x)

end Swift

/-- SwiftEC on the isogenous curve, then the isogeny; the identity where a denominator vanishes. -/
def swiftec (c : Swift p) (u t : GF p) (sign : Bool) : Option (GF p × GF p) :=
  let (h, X0, Y0) := (3 * u ^ 2 + 4 * c.a, c.X u, c.Y u)
  let (X, Y, Z) := (X0 * (h - t ^ 2) - 2 * t * h * Y0, -Y0 * (h - t ^ 2) - 2 * t * X0, h + t ^ 2)
  if Y * Z = 0 then none else
  let radicand := fun (n, D) => (n ^ 3 + c.a * n * D ^ 2 + c.b * D ^ 3) * D
  let (n, D) := firstSquare radicand (u * Z ^ 2 + 4 * Y ^ 2, Z ^ 2) (-X - u * Y, 2 * Y) (X - u * Y, 2 * Y)
  let (x, y) := (n / D, CNEG (SQRT (radicand (n, D))).2 sign / D ^ 2)
  affine (5 * c.image x * c.K x, y * c.derivative x, 125 * c.K x ^ 3)

end HashToGroup.Baseline
