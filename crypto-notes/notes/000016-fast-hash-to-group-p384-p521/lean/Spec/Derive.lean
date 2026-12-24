import Standards.Rfc9380
import Standards.Sec1

/-!
# DERIVE and its forms

Sections 2 and 3 of writeup/spec.md, in the same names and line by line. Fields, curves, byte strings, `OS2IP`,
`CMOV`, `is_square` and `sgn0` are those of note 000014.
-/
namespace HashToGroup
open Standards
open Rfc8017 (OS2IP)
open Rfc9380 (CMOV is_square sgn0_m_eq_1)
open Sec1 (clog2)

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

/-! ## 2 Notation and constants -/

/-- Homogeneous coordinates (X : Y : Z). -/
abbrev Triple (p : Nat) := GF p × GF p × GF p

/-- (X/Z, Y/Z), and the identity if Z = 0. -/
def affine : Triple p → Option (GF p × GF p)
  | (X, Y, Z) => if Z = 0 then none else some (X / Z, Y / Z)

def g (x : GF p) : GF p := x ^ 3 - 3 * x + E.b

def CNEG (u : GF p) (c : Bool) : GF p := CMOV u (-u) c

abbrev odd (u : GF p) : Bool := sgn0_m_eq_1 u

def SQRT (A : GF p) : Bool × GF p :=
  let y := A ^ ((p + 1) / 4)
  (y ^ 2 = A, y)

abbrev IS_SQUARE (A : GF p) : Bool := is_square A

def ETA : GF p := (SQRT ((4 - E.b ^ 2) / 3)).2
def X0 : GF p := (E.b - ETA E) / 2
def X1 : GF p := X0 E + ETA E

/-! ## 3 The function -/

/-- A half as a big-endian integer, cut to the bit length of p and reduced. -/
def half (X : Bytes) : GF p := .ofNat p (OS2IP X % 2 ^ clog2 p)

def halves (L : Nat) (bytes : Vector Byte (2 * L)) : GF p × GF p :=
  (half (bytes.toList.take L), half (bytes.toList.drop L))

def mix : GF p × GF p → GF p × GF p
  | (h0, h1) =>
    let s := h0 + h1
    let t := s + h1
    (s, t)

/-- Lines 1 to 5. The flags good, sq and other are returned too, for the test vectors. -/
def lines : GF p × GF p → (Bool × Bool × Bool) × Triple p
  | (s, t) =>
    let good := IS_SQUARE (g E (X0 E - ETA E * s ^ 2))  -- 1
    let r := CMOV t s good                              -- 2
    let W := CMOV (t ^ 2) (-s ^ 2) good
    let x := X0 E + ETA E * W                           -- 3
    let (sq, y) := SQRT (g E x)
    let y := CNEG y (sq && odd t)                       -- 4
    let other := !sq || (good && odd s)
    let X := CMOV x ((X1 E * W - ETA E) * r) other      -- 5
    let Z := CMOV 1 (W * r) other
    ((good, sq, other), (X, y, Z))

/-- Form B: the function as written, from s and t. -/
def formB (st : GF p × GF p) : Triple p := (lines E st).2

def DERIVE (L : Nat) (bytes : Vector Byte (2 * L)) : Triple p := formB E (mix (halves L bytes))

/-! ## 3.1 Equivalent forms -/

/-- Form A: two roots. -/
def formA : GF p × GF p → Triple p
  | (s, t) =>
    let (Ws, Wt) := (-s ^ 2, t ^ 2)
    let (xs, xt) := (X0 E + ETA E * Ws, X0 E + ETA E * Wt)
    let (good, ys) := SQRT (g E xs)
    let (second, yt) := SQRT (g E xt)
    let sq := good || second
    let r := CMOV t s good
    let W := CMOV Wt Ws good
    let x := CMOV xt xs good
    let y := CMOV yt ys good
    let y := CNEG y (sq && odd t)
    let other := !sq || (good && odd s)
    (CMOV x ((X1 E * W - ETA E) * r) other, y, CMOV 1 (W * r) other)

/-- Form C: affine, no inversion. -/
def formC : GF p × GF p → GF p × GF p
  | (s, t) =>
    let good := IS_SQUARE (g E (X0 E - ETA E * s ^ 2))
    let r := CMOV t s good
    let W := CMOV (t ^ 2) (-s ^ 2) good
    let x := X0 E + ETA E * W
    let A := g E x
    let D := CMOV (r ^ 2) 1 (r = 0)
    let G := (A * D ^ 2) ^ ((p - 3) / 4)
    let y := A * D * G
    let i := y * G
    let sq : Bool := i * D = 1
    let i := CNEG i (!sq)
    let j := CNEG i good
    let y := CNEG y (sq && odd t)
    let other := !sq || (good && odd s)
    CMOV (x, y) (X1 E - ETA E * j, y * j * i * r) other

/-- Form AC: affine, two powers. -/
def formAC : GF p × GF p → GF p × GF p
  | (s, t) =>
    let power (r W : GF p) : Bool × GF p × GF p × GF p :=
      let x := X0 E + ETA E * W
      let A := g E x
      let D := CMOV (r ^ 2) 1 (r = 0)
      let G := (A * D ^ 2) ^ ((p - 3) / 4)
      let y := A * D * G
      let i := y * G
      (i * D = 1, x, y, i)
    let (good, xs, ys, is) := power s (-s ^ 2)
    let (second, xt, yt, it) := power t (t ^ 2)
    let sq := good || second
    let r := CMOV t s good
    let x := CMOV xt xs good
    let y := CMOV yt ys good
    let i := CMOV it is good
    let i := CNEG i (!sq)
    let j := CNEG i good
    let y := CNEG y (sq && odd t)
    let other := !sq || (good && odd s)
    CMOV (x, y) (X1 E - ETA E * j, y * j * i * r) other

/-- Form C′: affine, with the symbol and the inverse of one number D. The E of the text is `e`. -/
def formC' : GF p × GF p → GF p × GF p
  | (s, t) =>
    let s₁ := CMOV s 1 (s = 0)
    let t₁ := CMOV t 1 (t = 0)
    let e := g E (X0 E - ETA E * s ^ 2) * s₁ * t₁
    let D := e * s₁ * t₁
    let good := IS_SQUARE D
    let i := e * CMOV s₁ t₁ good / D
    let W := CMOV (t ^ 2) (-s ^ 2) good
    let x := X0 E + ETA E * W
    let (sq, y) := SQRT (g E x)
    let y := CNEG y (sq && odd t)
    let other := !sq || (good && odd s)
    let j := CNEG (i ^ 2) good
    CMOV (x, y) (X1 E - ETA E * j, y * j * i) other

/-- Form D: the abscissa as a fraction (X, Z). -/
def formD : GF p × GF p → GF p × GF p
  | (s, t) =>
    let good := IS_SQUARE (g E (X0 E - ETA E * s ^ 2))
    let W := CMOV (t ^ 2) (-s ^ 2) good
    let sq := IS_SQUARE (g E (X0 E + ETA E * t ^ 2))
    let other := CMOV (!sq) (odd s) good
    (CMOV (X0 E + ETA E * W) (X1 E * W - ETA E) other, CMOV 1 W other)

end HashToGroup
