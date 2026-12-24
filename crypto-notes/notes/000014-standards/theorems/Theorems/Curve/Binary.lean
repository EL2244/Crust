import Standards.Domain
import Theorems.Curve.Chord
import Mathlib.Algebra.CharP.Two

/-! The points of `y² + x y = x³ + a x² + b` with `b ≠ 0` over a field of characteristic 2 form a group under the
operations of `Standards.Domain`, and it is the group of points of an elliptic curve in Mathlib. -/
namespace Standards.BinaryWeierstrass
open WeierstrassCurve
variable {F : Type} [Field F] [CharP F 2] [DecidableEq F] (B : BinaryWeierstrass F)

class Smooth : Prop where
  b : B.b ≠ 0

def toAffine : Affine F := ⟨1, B.a, 0, 0, B.b⟩

omit [DecidableEq F] in
theorem negY (x y : F) : B.toAffine.negY x y = x + y := by simp [Affine.negY, toAffine]; grind

theorem add_coords (P Q : B.toAffine.Point) : B.add (coords 1 P) (coords 1 Q) = coords 1 (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, P⟩
  · rw [← Affine.Point.zero_def, zero_add]; rfl
  rcases Q with _ | ⟨x₂, y₂, Q⟩
  · rw [← Affine.Point.zero_def, add_zero]; rfl
  simp only [coords, div_one, one_pow, add]
  split_ifs with h hx
  · rw [Affine.Point.add_of_Y_eq h.1 (by rw [negY]; grind)]
  · have hy : y₁ ≠ B.toAffine.negY x₂ y₂ := by rw [negY]; grind
    have h0 : x₁ ≠ 0 := by
      rintro rfl
      have := (Affine.equation_iff ..).1 P.1; have := (Affine.equation_iff ..).1 Q.1
      have : (y₁ + y₂) ^ 2 = 0 := by simp only [toAffine] at *; grind
      grind
    rw [Affine.Point.add_of_Y_ne hy]; dsimp only
    rw [Affine.slope_of_Y_ne hx hy, Affine.addY, negY, negY]
    have : (3 * x₁ ^ 2 + 2 * B.toAffine.a₂ * x₁ + B.toAffine.a₄ - B.toAffine.a₁ * y₁) / (y₁ - (x₁ + y₁)) =
        x₁ + y₁ / x₁ := by simp only [toAffine]; grind
    simp only [this]
    simp only [Affine.negAddY, Affine.addX, toAffine]
    congr 2 <;> grind
  · rw [Affine.Point.add_of_X_ne hx]; dsimp only
    rw [Affine.slope_of_X_ne hx, Affine.addY, negY, CharTwo.sub_eq_add y₁,
      CharTwo.sub_eq_add x₁, add_comm y₁, add_comm x₁ x₂]
    simp only [Affine.negAddY, Affine.addX, toAffine]
    congr 2 <;> grind

omit [DecidableEq F] in
theorem neg_coords (P : B.toAffine.Point) : neg (coords 1 P) = coords 1 (-P) := by
  rcases P with _ | ⟨x, y, P⟩
  · rfl
  · rw [Affine.Point.neg_some]; simp only [coords, negY, neg, div_one, one_pow]

omit [DecidableEq F] in
theorem onCurve_iff [h : B.Smooth] (P : Option (F × F)) : B.OnCurve P ↔ ∃ Q : B.toAffine.Point, coords 1 Q = P := by
  have hΔ : B.toAffine.Δ ≠ 0 := by
    have : B.toAffine.Δ = B.b := by simp only [toAffine, Δ, b₂, b₄, b₆, b₈]; grind
    simp [this, h.b]
  have e (x y) : B.toAffine.Nonsingular x y ↔ B.OnCurve (some (x, y)) := by
    rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, Affine.equation_iff]; simp [toAffine, OnCurve]
  constructor
  · rcases P with _ | ⟨x, y⟩
    exacts [fun _ => ⟨0, rfl⟩, fun h => ⟨.some x y ((e x y).2 h), by simp [coords]⟩]
  · rintro ⟨_ | ⟨x, y, h⟩, rfl⟩
    exacts [trivial, by simpa [coords] using (e x y).1 h]

/-- The points of the curve. -/
abbrev Point := {P // B.OnCurve P}

variable {B} [h : B.Smooth]

/-- The points are Mathlib's. -/
noncomputable def Point.ofAffine : B.toAffine.Point ≃ B.Point :=
  .ofBijective (fun Q => ⟨coords 1 Q, (B.onCurve_iff _).2 ⟨Q, rfl⟩⟩)
    ⟨fun _ _ e => coords_injective one_ne_zero (congrArg Subtype.val e),
     fun P => let ⟨Q, e⟩ := (B.onCurve_iff _).1 P.2; ⟨Q, Subtype.ext e⟩⟩

instance : Zero B.Point := ⟨⟨none, trivial⟩⟩
instance : Add B.Point := ⟨fun P Q => ⟨B.add P.1 Q.1, by
  obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
  obtain ⟨Q, rfl⟩ := Point.ofAffine.surjective Q
  exact (B.onCurve_iff _).2 ⟨_, (B.add_coords P Q).symm⟩⟩⟩
instance : Neg B.Point := ⟨fun P => ⟨neg P.1, by
  obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
  exact (B.onCurve_iff _).2 ⟨_, (B.neg_coords P).symm⟩⟩⟩

theorem Point.ofAffine_add (P Q : B.toAffine.Point) : ofAffine (P + Q) = ofAffine P + ofAffine Q :=
  Subtype.ext (B.add_coords P Q).symm

noncomputable instance : AddCommGroup B.Point :=
  groupOfInjective Point.ofAffine.symm Point.ofAffine.symm.injective (Point.ofAffine.symm_apply_eq.2 rfl)
    (fun P Q => by rw [Equiv.symm_apply_eq, Point.ofAffine_add]; simp)
    (fun P => by
      obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply]; exact Subtype.ext (B.neg_coords P))

/-- The group of points is Mathlib's. -/
noncomputable def Point.equivAffine : B.toAffine.Point ≃+ B.Point := ⟨ofAffine, ofAffine_add⟩

theorem Point.val_add (P Q : B.Point) : (P + Q).1 = B.add P.1 Q.1 := rfl
theorem Point.val_nsmul (k : ℕ) (P : B.Point) : (k • P).1 = B.mul k P.1 :=
  (iterate_nsmul (fun a (P : B.Point) => a = P.1) rfl rfl (by rintro _ _ P Q rfl rfl; rfl) k).symm

instance [Finite F] : Finite B.Point := inferInstanceAs (Finite {_P // _})

omit h in
/-- The sum of two points with different `x` as SEC 1, 2.2.2, writes it. -/
theorem add_of_ne {x₁ y₁ x₂ y₂ : F} (hx : x₁ ≠ x₂) : B.add (some (x₁, y₁)) (some (x₂, y₂)) =
    let l := (y₁ + y₂) / (x₁ + x₂); let x₃ := l ^ 2 + l + x₁ + x₂ + B.a; some (x₃, l * (x₁ + x₃) + x₃ + y₁) := by
  simp only [add, hx, false_and, ite_false, add_comm y₂, add_comm x₂]
  congr 2 <;> grind

omit h in
/-- The double of a point in the forms of SEC 1, 2.2.2, and of SP 800-186, A.2.1. -/
theorem add_self {x y : F} (hx : x ≠ 0) : B.add (some (x, y)) (some (x, y)) =
    let l := x + y / x; let x₃ := l ^ 2 + l + B.a; some (x₃, x ^ 2 + (l + 1) * x₃) := by
  have : y ≠ x + y := by simpa using hx
  simp only [add, this, and_false, ite_false, ite_true]
  congr 2 <;> grind

omit [DecidableEq F] h in
theorem double_x {x y : F} (hx : x ≠ 0) (hP : B.OnCurve (some (x, y))) :
    (x + y / x) ^ 2 + (x + y / x) + B.a = x ^ 2 + B.b / x ^ 2 := by
  rw [OnCurve] at hP; field_simp; grind

end Standards.BinaryWeierstrass
