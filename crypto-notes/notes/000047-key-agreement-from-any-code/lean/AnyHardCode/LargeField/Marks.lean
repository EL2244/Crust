import AnyHardCode.LargeField.Projectors

/-! # Marked codes

A marked code has numbers written on some of its columns, and a chosen point in some of the numbered columns. On the way
down the staircase we first number the columns one by one, and then choose the points one by one. Each of these `2n` steps
has fewer than `p` choices. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity

/-- A code with marks. -/
@[ext] structure Marked (F : Type) [Field F] (n : ℕ) : Type where
  code : Code F n
  /-- The number that is written on a column, if any. -/
  number : Fin n → Option (Fin n)
  /-- The scalar of the chosen point of a column, or 0 if there is none. -/
  point : Fin n → F

namespace Marked
variable {F : Type} [Field F] {n : ℕ} (g : Mask F n) (y : Marked F n)

theorem injective : Function.Injective fun y : Marked F n => (y.code, y.number, y.point) := by
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  rfl

instance [Finite F] : Finite (Marked F n) := .of_injective _ injective

instance [Coded F] : Coded (Marked F n) := .comap (fun y : Marked F n => (y.code, y.number, y.point)) injective

/-- The marks travel with the columns. -/
instance : MulAction (Mask F n) (Marked F n) where
  smul g y := ⟨g • y.code, fun j => y.number (g.perm.symm j), g.onWords y.point⟩
  one_smul y := Marked.ext (one_smul _ y.code) rfl (Mask.onWords_one _)
  mul_smul g h y := Marked.ext (mul_smul g h y.code) rfl (Mask.onWords_mul ..)

@[simp] theorem smul_number (j) : (g • y).number j = y.number (g.perm.symm j) := rfl
@[simp] theorem smul_point (j) : (g • y).point j = g.scale (g.perm.symm j) * y.point (g.perm.symm j) := rfl

/-- Writing the number `r` on the column `i`. -/
def withNumber (r : Fin n) (y : Marked F n) (i : Fin n) : Marked F n :=
  ⟨y.code, fun j => if j = i then some r else y.number j, y.point⟩

/-- Choosing the point with the scalar `c` in the column that has the number `r`. -/
def withPoint (r : Fin n) (y : Marked F n) (c : Fˣ) : Marked F n :=
  ⟨y.code, y.number, fun j => if y.number j = some r then c else y.point j⟩

/-- The code `x` with its first `j` columns numbered, and the unit vectors chosen in its first `k` columns. -/
def stage (x : Code F n) (j k : ℕ) : Marked F n :=
  ⟨x, fun i => if i.1 < j then some i else none, fun i => if i.1 < k then 1 else 0⟩

variable (x : Code F n) (r : Fin n)

theorem smul_unmarked : g • stage x 0 0 = stage (g • x) 0 0 :=
  Marked.ext rfl (funext fun _ => by simp [stage]) (funext fun _ => by simp [stage])

theorem smul_withNumber (i : Fin n) : g • withNumber r y i = withNumber r (g • y) (g.perm i) :=
  Marked.ext rfl (funext fun j => by simp [withNumber, Equiv.symm_apply_eq]) rfl

theorem smul_withPoint (k : ℕ) (c : Fˣ) : g • withPoint r (stage x n k) c = withPoint r (g • stage x n k) (g.scale r * c) :=
  Marked.ext rfl rfl (funext fun j => by by_cases h : g.perm.symm j = r <;> simp [withPoint, stage, h])

theorem withNumber_stage : withNumber r (stage x r 0) r = stage x (r + 1) 0 :=
  Marked.ext rfl (funext fun j => by simp only [withNumber, stage]; grind) rfl

theorem withPoint_stage : withPoint r (stage x n r) 1 = stage x n (r + 1) :=
  Marked.ext rfl rfl (funext fun j => by
    simp only [withPoint, stage, j.2, ite_true, Option.some.injEq, Fin.ext_iff, Units.val_one]
    split_ifs <;> first | rfl | omega)

/-- Where a point came from, as far as the marks tell. -/
def origin (α : Point F n) : Option (Fin n) × F := (y.number α.1, (α.2⁻¹ : Fˣ) * y.point α.1)

theorem origin_smul (α : Point F n) : (g • y).origin (g • α) = y.origin α := by simp [origin, mul_assoc]

/-- At the last stage, the marks give the mask away. -/
theorem origin_injective : Function.Injective (stage x n n).origin := fun α β h => by
  simpa [origin, stage, Prod.ext_iff, Units.ext_iff] using h

end Marked
end AnyHardCode.LargeField
