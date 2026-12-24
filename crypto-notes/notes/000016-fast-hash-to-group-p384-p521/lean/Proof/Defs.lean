import Proof.Layout
import NistP.Formulas.Repr
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Two maps from pairs of field elements to an odd-order curve y^2 = g(x) = x^3 - 3x + b

The maps as the proofs use them; Proof/Twin joins them to the definitions in Spec.
-/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

/-! ## Distributions on finite sets -/

/-- The number of preimages of y. -/
noncomputable def fibre {α β : Type*} [Fintype α] (f : α → β) (y : β) : ℕ := #{a | f a = y}

/-- Statistical distance (half the L1 distance) of f(a), a uniform, from the uniform law on β. -/
noncomputable def tv {α β : Type*} [Fintype α] [Fintype β] (f : α → β) : ℝ :=
  (1 / 2) * ∑ y, |(fibre f y : ℝ) / Fintype.card α - 1 / Fintype.card β|

/-- A sampler with coins in Ω is exact for y if its successful runs correspond one to one to the
elements a of S with f a = y: every output is such an element and each comes from exactly one coin. -/
def ExactOn {Ω α β : Type*} (f : α → β) (S : Set α) (y : β) (sample : Ω → Option α) : Prop :=
  (∀ ω a, sample ω = some a → a ∈ S ∧ f a = y) ∧
    ∀ a ∈ S, f a = y → ∃! ω, sample ω = some a

variable (C : Curve)

/-- The cubic. -/
def g (x : C.F) : C.F := x ^ 3 + (-3) * x + C.b

/-- The trace of Frobenius. -/
def trace : ℤ := C.p + 1 - C.n

variable {C}

/-- Parity of the representative in [0, p). -/
def odd (x : C.F) : Prop := x.val % 2 = 1

/-- The power a^((p+1)/4): a square root of a or of -a (for p = 7 mod 8, the one that is itself a square). -/
def root (a : C.F) : C.F := a ^ ((C.p + 1) / 4)

/-- The point with homogeneous coordinates (X : Y : Z); the point at infinity if Z = 0 (or if the
triple is not on the curve, which the theorems exclude). -/
noncomputable def toPt (T : C.F × C.F × C.F) : C.Point :=
  if T.2.2 = 0 then 0
  else if h : (short (-3 : C.F) C.b).Nonsingular (T.1 / T.2.2) (T.2.1 / T.2.2) then .some _ _ h else 0

/-- The triple T is a valid homogeneous representation of P (never (0 : 0 : 0)). -/
def Reps (P : C.Point) (T : C.F × C.F × C.F) : Prop := Rep.proj P T.1 T.2.1 T.2.2

/-- The abscissa (0 at infinity). -/
def xOf : C.Point → C.F
  | .zero => 0
  | .some x _ _ => x

/-- The ordinate (0 at infinity). -/
def yOf : C.Point → C.F
  | .zero => 0
  | .some _ y _ => y

variable (C)

/-- Constants of the order-three Moebius map that permutes the roots of g:
eta is the square one of the two roots of 3 eta^2 = 4 - b^2, and x0 = (b - eta) / 2. -/
structure Consts where
  eta : C.F
  x0 : C.F
  eta_sq : 3 * eta ^ 2 = 4 - (C.b : C.F) ^ 2
  eta_isSquare : IsSquare eta
  x0_eq : 2 * x0 + eta = C.b

/-- Further constants of the fourth-root map. -/
structure ConstsFourth extends Consts C where
  B : C.F
  Binv : C.F
  K : C.F
  sqrt2 : C.F
  p_mod : C.p % 16 = 15
  B_eq : 12 * B = C.b
  Binv_eq : B * Binv = 1
  K_eq : K = -3 * Binv ^ 2
  sqrt2_sq : sqrt2 ^ 2 = 2

variable {C}

namespace Consts
variable (k : Consts C)

def x1 : C.F := k.x0 + k.eta

/-! ## DERIVE -/

/-- Line 1: the selector. -/
def good (s : C.F) : Prop := IsSquare (g C (k.x0 - k.eta * s ^ 2))

/-- Lines 1 to 5: homogeneous output. -/
noncomputable def codeCore (s t : C.F) : C.F × C.F × C.F :=
  let r := if k.good s then s else t
  let W := if k.good s then -s ^ 2 else t ^ 2
  let x := k.x0 + k.eta * W
  let A := g C x
  let y := root A
  let sq := y ^ 2 = A
  let y := if odd t ∧ sq then -y else y
  if ¬sq ∨ (k.good s ∧ odd s) then ((k.x1 * W - k.eta) * r, y, W * r) else (x, y, 1)

/-- The point that lines 1 to 5 return. -/
noncomputable def mapCore (st : C.F × C.F) : C.Point := toPt (k.codeCore st.1 st.2)

/-- The affine form: one symbol and one power, no inversion. -/
noncomputable def affineForm (s t : C.F) : C.F × C.F :=
  let r := if k.good s then s else t
  let D := if k.good s then s ^ 2 else t ^ 2
  let x := k.x0 + k.eta * (if k.good s then -D else D)
  let A := g C x
  let D := if D = 0 then 1 else D
  let G := (A * D * D) ^ ((C.p - 3) / 4)
  let y := A * D * G
  let i := y * G
  let sq := i * D = 1
  let i := if sq then i else -i
  let y := if odd t ∧ sq then -y else y
  let iw := if k.good s then -i else i
  if ¬sq ∨ (k.good s ∧ odd s) then (k.x1 - k.eta * iw, y * iw * (i * r)) else (x, y)

/-- The form with two independent powers and no symbol. -/
noncomputable def twoRootForm (s t : C.F) : C.F × C.F × C.F :=
  let xs := k.x0 - k.eta * s ^ 2
  let xt := k.x0 + k.eta * t ^ 2
  let ys := root (g C xs)
  let yt := root (g C xt)
  let gd := ys ^ 2 = g C xs
  let sq := gd ∨ yt ^ 2 = g C xt
  let r := if gd then s else t
  let W := if gd then -s ^ 2 else t ^ 2
  let x := if gd then xs else xt
  let y := if gd then ys else yt
  let y := if odd t ∧ sq then -y else y
  if ¬sq ∨ (gd ∧ odd s) then ((k.x1 * W - k.eta) * r, y, W * r) else (x, y, 1)

/-- The abscissa alone, as a fraction X / Z, from two symbols and no power. -/
noncomputable def xOnlyForm (s t : C.F) : C.F × C.F :=
  let W := if k.good s then -s ^ 2 else t ^ 2
  let sq := k.good s ∨ IsSquare (g C (k.x0 + k.eta * t ^ 2))
  if ¬sq ∨ (k.good s ∧ odd s) then (k.x1 * W - k.eta, W) else (k.x0 + k.eta * W, 1)

/-- The total branch, which lines 1 to 5 take when s is not good. -/
noncomputable def mapTotal (t : C.F) : C.Point :=
  let x := k.x0 + k.eta * t ^ 2
  let y := root (g C x)
  toPt (if y ^ 2 = g C x then (x, if odd t then -y else y, 1)
    else ((k.x1 * t ^ 2 - k.eta) * t, y, t ^ 2 * t))

/-- The number of s that are not good. -/
noncomputable def bad : ℕ := #{s : C.F | ¬k.good s}

/-- The root of a or of -a with the given parity, for a ≠ 0. -/
noncomputable def rootPar (a : C.F) (o : Prop) : C.F := if odd (root a) ↔ o then root a else -root a

/-- A finite point is P0, the image of (0, 0), if it has abscissa x0 and the principal root as ordinate. -/
def IsP0 (P : C.Point) : Prop := xOf P = k.x0 ∧ root (yOf P ^ 2) = yOf P

/-- The preimage sampler of lines 1 to 5. The coin is a side (the abscissa itself, or its preimage under the
Moebius map) and a field element w that fills the other input. -/
noncomputable def sampleCore (P : C.Point) (c : Bool × C.F) : Option (C.F × C.F) :=
  let X := xOf P
  let Y := yOf P
  let w := c.2
  if c.1 then
    let W := k.eta / (k.x1 - X)
    if IsSquare W then
      let t := root W
      let t := if root (-(Y * t ^ 3) ^ 2) = Y * t ^ 3 then t else -t
      if k.good w then none else some (w, t)
    else
      let s := rootPar W True
      if odd w ↔ root ((Y * s ^ 3) ^ 2) = Y * s ^ 3 then some (s, w) else none
  else
    let W := (X - k.x0) / k.eta
    let neg := root (Y ^ 2) ≠ Y
    if IsSquare W ∧ W ≠ 0 then
      if k.good w then none else some (w, rootPar W neg)
    else
      if odd w ↔ neg then some (rootPar W False, w) else none

end Consts

/-! ## The fourth-root map -/

/-- The primitive: one power gives z and r with z^2 = s or -s, and r^2 q = z. -/
def nested (s q : C.F) : C.F × C.F :=
  let rho := (s * q ^ 2) ^ ((C.p - 7) / 8)
  let r := rho * s * q
  (r ^ 2 * q, r)

/-- Complete addition in homogeneous coordinates for a = -3 (Renes, Costello, Batina, Algorithm 4). -/
def addProj (S T : C.F × C.F × C.F) : C.F × C.F × C.F :=
  let xx := S.1 * T.1
  let yy := S.2.1 * T.2.1
  let zz := S.2.2 * T.2.2
  let xy := (S.1 + S.2.1) * (T.1 + T.2.1) - xx - yy
  let yz := (S.2.1 + S.2.2) * (T.2.1 + T.2.2) - yy - zz
  let xz := (S.1 + S.2.2) * (T.1 + T.2.2) - xx - zz
  let u := 3 * (xz - C.b * zz)
  let m := yy - u
  let n := yy + u
  let v := 3 * (C.b * xz - 3 * zz - xx)
  let w := 3 * xx - 3 * zz
  (xy * n - yz * v, n * m + w * v, yz * m + xy * w)

namespace ConstsFourth
variable (k : ConstsFourth C)

/-- Line 3: the radicand q(s). -/
def q (s : C.F) : C.F :=
  k.B * (((1 - s) ^ 2 + 16 * s) ^ 3 + k.K * s * (1 - s) * (1 - s) ^ 3)

/-- Line 5: the first point. -/
noncomputable def first (sq : Prop) (u v z : C.F) : C.F × C.F × C.F :=
  let x := if sq then k.x0 + k.eta * u ^ 2 else k.toConsts.x1 * u ^ 2 - k.eta
  let j := if sq then 1 else u
  (x * j * v, z, j ^ 3 * v)

/-- Lines 6 and 7: the second point. -/
noncomputable def second (sq : Prop) (s z r : C.F) : C.F × C.F × C.F :=
  let l := 1 - s
  let n := l ^ 2 + 16 * s
  let m := if sq then 1 else l + 4 * z
  let c := if sq then 0 else k.K * s * l
  let e := (if sq then 1 + z else k.sqrt2 * (1 - z)) * m
  let f := r * e
  ((n * m ^ 2 + c * l) * f, m ^ 3 - c, k.Binv * z * e ^ 2 * f)

/-- Lines 1 to 7: the two points. -/
noncomputable def parts (u v : C.F) : (C.F × C.F × C.F) × (C.F × C.F × C.F) :=
  let v := if v = 0 then 1 else v
  let s := g C (k.x0 + k.eta * u ^ 2) * v ^ 2
  let zr := nested s (k.q s)
  let sq := zr.1 ^ 2 = s
  let r := if odd u then -zr.2 else zr.2
  (k.first sq u v zr.1, k.second sq s zr.1 r)

/-- Lines 1 to 8: homogeneous output. -/
noncomputable def codeFourth (u v : C.F) : C.F × C.F × C.F := addProj (k.parts u v).1 (k.parts u v).2

/-- The fourth-root map. -/
noncomputable def mapFourth (uv : C.F × C.F) : C.Point :=
  toPt (k.parts uv.1 uv.2).1 + toPt (k.parts uv.1 uv.2).2

/-- The second point as a function of s and of a sign. -/
noncomputable def secondPt (s : C.F) (neg : Bool) : C.Point :=
  let zr := nested s (k.q s)
  toPt (k.second (zr.1 ^ 2 = s) s zr.1 (if neg then -zr.2 else zr.2))

/-- The preimage sampler of the fourth-root map. The coin is s and a sign. -/
noncomputable def sampleFourth (P : C.Point) (c : C.F × Bool) : Option (C.F × C.F) :=
  let s := c.1
  let z := (nested s (k.q s)).1
  let Q := P - k.secondPt s c.2
  let U := if z ^ 2 = s then (xOf Q - k.x0) / k.eta else k.eta / (k.toConsts.x1 - xOf Q)
  let u := Consts.rootPar U (c.2 = true)
  if s = 0 ∨ Q = 0 ∨ ¬IsSquare U ∨ (U = 0 ∧ c.2 = true) then none
  else some (u, if z ^ 2 = s then z / yOf Q else z / (yOf Q * u ^ 3))

end ConstsFourth

/-! ## Byte strings -/

/-- A string of bytes as a big-endian number. -/
def beNat {m : ℕ} (b : Fin m → Fin 256) : ℕ := ∑ i : Fin m, (b i : ℕ) * 256 ^ (m - 1 - i)

/-- Strings of the length of an encoded field element. -/
abbrev Bytes (C : Curve) [C.Layout] := Fin C.bytes → Fin 256

section
variable [C.Layout]

/-- A field element from bytes: big-endian, masked to the bit length of p, reduced modulo p. -/
def toField (b : Bytes C) : C.F := ((beNat b % 2 ^ C.bits : ℕ) : C.F)

/-- A map f on pairs of field elements, read from bytes: the input is two strings, first half
and second half. -/
def fromBytes (f : C.F × C.F → C.Point) (b : Bytes C × Bytes C) : C.Point := f (toField b.1, toField b.2)

/-- The string with number x + pad 2^bits: the representative of x in [0, p) with padding bits. -/
def ofField (x : C.F) (pad : Fin (2 ^ (8 * C.bytes - C.bits))) : Bytes C := fun i =>
  ⟨(x.val + pad * 2 ^ C.bits) / 256 ^ (C.bytes - 1 - i) % 256, Nat.mod_lt _ (by norm_num)⟩

end

/-- The bound on character sums that the distance of the fourth-root map rests on: for every nontrivial character psi
of the group of points, the sum of chi(x(P) - c) psi(P) over the finite points is at most beta.
Weil's theorem gives beta = 2 sqrt p + 1 for c = x0 and c = x1. -/
def CharBoundAt (C : Curve) (c : C.F) (β : ℝ) : Prop :=
  ∀ ψ : AddChar C.Point ℂ, ψ ≠ 1 →
    ‖∑ P ∈ univ.erase (0 : C.Point), ((quadraticChar C.F (xOf P - c) : ℤ) : ℂ) * ψ P‖ ≤ β

end HashToGroup.Proof
