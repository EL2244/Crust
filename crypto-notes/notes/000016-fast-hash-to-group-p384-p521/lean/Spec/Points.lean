import Spec.Sums
import Theorems.Sp800186.Curves

/-! # The group of points

`E.Point` is the group of note 000014: the solutions of the equation and `none`, under `E.add`. -/
namespace HashToGroup
open Standards Sp800186

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p))

/-- The order of the group. -/
noncomputable def N : ℕ := Nat.card E.Point

/-- The trace. -/
noncomputable def τ : ℤ := p + 1 - N E

/-- The curves for which the text holds. `Smooth` says that 4a³ + 27b² ≠ 0. -/
class Admissible : Prop extends E.Smooth where
  a_eq : E.a = -3
  odd_order : Odd (N E)
  p_mod : p % 8 = 7

/-- The same with p ≡ 3 mod 4 only. -/
class OddOrder : Prop extends E.Smooth where
  a_eq : E.a = -3
  odd_order : Odd (N E)
  p_mod : p % 4 = 3
  three_lt : 3 < p

/-- The triple is (x Z : y Z : Z) with Z ≠ 0 for a point (x, y), and (0 : Y : 0) with Y ≠ 0 for the identity. -/
def Represents : Triple p → E.Point → Prop
  | (X, Y, Z), ⟨none, _⟩ => X = 0 ∧ Y ≠ 0 ∧ Z = 0
  | (X, Y, Z), ⟨some (x, y), _⟩ => X = x * Z ∧ Y = y * Z ∧ Z ≠ 0

open Classical in
/-- A pair of coordinates as a point. The second case does not occur under the claims of totality. -/
noncomputable def toPoint (P : Option (GF p × GF p)) : E.Point := if h : E.OnCurve P then ⟨P, h⟩ else 0

/-- The point that a triple represents. -/
noncomputable def point (T : Triple p) : E.Point := toPoint E (affine T)

/-- The map from pairs (h0, h1) of field elements, and from bytes. -/
noncomputable def onPairs (h : GF p × GF p) : E.Point := point E (formB E (mix h))
noncomputable def onBytes (L : ℕ) (bytes : Vector Byte (2 * L)) : E.Point := point E (DERIVE E L bytes)

noncomputable def totalBranch (t : GF p) : E.Point := point E (TOTAL E t)

namespace FourthRoot
noncomputable def onPairs (uv : GF p × GF p) : E.Point := point E (MAP E uv)
noncomputable def onBytes (L : ℕ) (bytes : Vector Byte (2 * L)) : E.Point := point E (DERIVE E L bytes)
end FourthRoot

abbrev E384 := P384.weierstrass
abbrev E521 := P521.weierstrass

instance : E384.Smooth := Curve.Smooth.weierstrass _
instance : E521.Smooth := Curve.Smooth.weierstrass _

/-! Finite types, for the uniform distribution. -/
noncomputable instance : Fintype E.Point := .ofFinite _
instance : Nonempty E.Point := ⟨0⟩
instance : Nonempty (GF p) := ⟨0⟩
instance {n} : Nonempty (Fin (2 ^ n)) := ⟨0⟩
noncomputable instance {n} : Fintype (Vector Byte n) :=
  .ofInjective (fun (X : Vector Byte n) (i : Fin n) => X[i].toFin) fun _ _ h =>
    Vector.ext fun i hi => BitVec.eq_of_toFin_eq (congrFun h ⟨i, hi⟩)

end HashToGroup
