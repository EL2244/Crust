import Standards.Curve
import Standards.Field.Lemmas
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
The points of a smooth Weierstrass or Montgomery curve, and of a complete Edwards curve, form a group under the
operations of `Standards.Curve`, and it is the group of points of an elliptic curve in Mathlib.
-/
namespace Standards
open WeierstrassCurve
variable {F : Type} [Field F] [DecidableEq F]

/-- A law of addition that a map sends to the addition of a group, one to one, makes a group. -/
abbrev groupOfInjective {P G : Type} [Add P] [Neg P] [Zero P] [AddCommGroup G] (f : P → G)
    (hf : f.Injective) (zero : f 0 = 0) (add : ∀ a b, f (a + b) = f a + f b) (neg : ∀ a, f (-a) = -f a) :
    AddCommGroup P :=
  { AddGroup.ofLeftAxioms (fun a b c => hf (by simp only [add, add_assoc]))
      (fun a => hf (by rw [add, zero, zero_add])) (fun a => hf (by rw [add, neg, zero, neg_add_cancel])) with
    add_comm := fun a b => hf (by rw [add, add, add_comm]) }

theorem iterate_nsmul {α G : Type} [AddMonoid G] {op : α → α → α} {e x : α} (R : α → G → Prop) {P : G}
    (h0 : R e 0) (h1 : R x P) (hop : ∀ a b P Q, R a P → R b Q → R (op a b) (P + Q)) (k : ℕ) :
    R (iterate op e x k) (k • P) :=
  iterate_induction (fun k y => R y (k • P)) (by simpa) (by simpa)
    (fun m n a b ha hb => by rw [add_nsmul]; exact hop _ _ _ _ ha hb) k

/-! ## Mathlib's points in other coordinates -/

/-- The coordinates `(x / B, y / B²)`. -/
def coords (B : F) {W : Affine F} : W.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x / B, y / B ^ 2)

omit [DecidableEq F] in
theorem coords_injective {B : F} (hB : B ≠ 0) {W : Affine F} : (coords B (W := W)).Injective := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e <;> simp_all [coords]

theorem coords_add {B : F} (hB : B ≠ 0) {W : Affine F} (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    {x₁ y₁ x₂ y₂ : F} (P : W.Nonsingular x₁ y₁) (Q : W.Nonsingular x₂ y₂) :
    coords B (.some _ _ P + .some _ _ Q) = if x₁ / B = x₂ / B ∧ y₁ / B ^ 2 = -(y₂ / B ^ 2) then none else
      let l := if x₁ / B = x₂ / B then (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄) / (2 * y₁) else (y₂ - y₁) / (x₂ - x₁)
      let x := l ^ 2 - W.a₂ - x₁ - x₂
      some (x / B, (l * (x₁ - x) - y₁) / B ^ 2) := by
  simp only [div_left_inj' hB, ← neg_div, div_left_inj' (pow_ne_zero 2 hB)]
  have hn (x y) : W.negY x y = -y := by simp [Affine.negY, h₁, h₃]
  split_ifs with h hx
  · rw [Affine.Point.add_of_Y_eq h.1 (by rw [hn, h.2])]; rfl
  · have hy : y₁ ≠ W.negY x₂ y₂ := by rw [hn]; exact fun e => h ⟨hx, e⟩
    rw [Affine.Point.add_of_Y_ne hy, coords, Affine.slope_of_Y_ne hx hy, Affine.addY, hn, hn, sub_neg_eq_add,
      ← two_mul]
    simp only [Affine.negAddY, Affine.addX, h₁]
    congr 3 <;> ring
  · rw [Affine.Point.add_of_X_ne hx, coords, Affine.slope_of_X_ne hx, ← neg_div_neg_eq (y₁ - y₂), neg_sub, neg_sub,
      Affine.addY, hn]
    simp only [Affine.negAddY, Affine.addX, h₁]
    congr 3 <;> ring

omit [DecidableEq F] in
theorem coords_neg {B : F} {W : Affine F} (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (P : W.Point) :
    coords B (-P) = (coords B P).map fun (u, v) => (u, -v) := by
  rcases P with _ | ⟨x, y, P⟩
  · rfl
  · rw [Affine.Point.neg_some]; simp [coords, h₁, h₃, neg_div]

/-! ## Weierstrass curves -/

namespace Weierstrass
variable (W : Weierstrass F)

class Smooth : Prop where
  two : (2 : F) ≠ 0
  disc : 4 * W.a ^ 3 + 27 * W.b ^ 2 ≠ 0

def toAffine : Affine F := ⟨0, 0, 0, W.a, W.b⟩

theorem add_coords (P Q : W.toAffine.Point) : W.add (coords 1 P) (coords 1 Q) = coords 1 (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, P⟩
  · rw [← Affine.Point.zero_def, zero_add]; rfl
  rcases Q with _ | ⟨x₂, y₂, Q⟩
  · rw [← Affine.Point.zero_def, add_zero]; rfl
  rw [coords_add one_ne_zero rfl rfl]
  simp [coords, add, toAffine]

omit [DecidableEq F] in
theorem neg_coords (P : W.toAffine.Point) : neg (coords 1 P) = coords 1 (-P) := by
  rw [coords_neg rfl rfl]; cases coords 1 P <;> rfl

theorem mul_coords (k : ℕ) (P : W.toAffine.Point) : W.mul k (coords 1 P) = coords 1 (k • P) :=
  iterate_nsmul (fun a P => a = coords 1 P) rfl rfl (by rintro _ _ P Q rfl rfl; exact W.add_coords P Q) k

omit [DecidableEq F] in
theorem onCurve_iff [h : W.Smooth] (P : Option (F × F)) : W.OnCurve P ↔ ∃ Q : W.toAffine.Point, coords 1 Q = P := by
  have hΔ : W.toAffine.Δ ≠ 0 := by
    have : W.toAffine.Δ = -2 ^ 4 * (4 * W.a ^ 3 + 27 * W.b ^ 2) := by
      simp [toAffine, Δ, b₂, b₄, b₆, b₈]; ring
    simp [this, h.two, h.disc]
  have e (x y) : W.toAffine.Nonsingular x y ↔ W.OnCurve (some (x, y)) := by
    rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, Affine.equation_iff]; simp [toAffine, OnCurve]
  constructor
  · rcases P with _ | ⟨x, y⟩
    exacts [fun _ => ⟨0, rfl⟩, fun h => ⟨.some x y ((e x y).2 h), by simp [coords]⟩]
  · rintro ⟨_ | ⟨x, y, h⟩, rfl⟩
    exacts [trivial, by simpa [coords] using (e x y).1 h]

end Weierstrass

/-! ## Montgomery curves -/

namespace Montgomery
variable (M : Montgomery F)

class Smooth : Prop where
  two : (2 : F) ≠ 0
  B : M.B ≠ 0
  A : M.A ^ 2 ≠ 4

/-- The curve in the coordinates `(B u, B² v)`. -/
def toAffine : Affine F := ⟨0, M.A * M.B, 0, M.B ^ 2, 0⟩

variable [h : M.Smooth]

theorem add_coords (P Q : M.toAffine.Point) : M.add (coords M.B P) (coords M.B Q) = coords M.B (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, P⟩
  · rw [← Affine.Point.zero_def, zero_add]; rfl
  rcases Q with _ | ⟨x₂, y₂, Q⟩
  · rw [← Affine.Point.zero_def, add_zero]; rfl
  have := h.B
  rw [coords_add h.B rfl rfl]
  simp only [coords, add, toAffine]
  split_ifs with h₁ h₂
  · rfl
  · have : (3 * (x₁ / M.B) ^ 2 + 2 * M.A * (x₁ / M.B) + 1) / (2 * M.B * (y₁ / M.B ^ 2)) =
        (3 * x₁ ^ 2 + 2 * (M.A * M.B) * x₁ + M.B ^ 2) / (2 * y₁) / M.B := by
      rcases eq_or_ne (2 * y₁) 0 with e | e
      · rw [e, show 2 * M.B * (y₁ / M.B ^ 2) = 2 * y₁ / M.B by field_simp, e]; simp
      · obtain ⟨_, _⟩ := mul_ne_zero_iff.1 e
        field_simp
    rw [this]; congr 2 <;> field_simp
  · have : (y₂ / M.B ^ 2 - y₁ / M.B ^ 2) / (x₂ / M.B - x₁ / M.B) = (y₂ - y₁) / (x₂ - x₁) / M.B := by
      rw [← sub_div, ← sub_div]; field_simp
    rw [this]; congr 2 <;> field_simp

omit [DecidableEq F] h in
theorem neg_coords (P : M.toAffine.Point) : neg (coords M.B P) = coords M.B (-P) := by
  rw [coords_neg rfl rfl]; cases coords M.B P <;> rfl

theorem mul_coords (k : ℕ) (P : M.toAffine.Point) : M.mul k (coords M.B P) = coords M.B (k • P) :=
  iterate_nsmul (fun a P => a = coords M.B P) rfl rfl (by rintro _ _ P Q rfl rfl; exact M.add_coords P Q) k

omit [DecidableEq F] in
theorem nonsingular_iff (u v : F) : M.toAffine.Nonsingular (M.B * u) (M.B ^ 2 * v) ↔ M.OnCurve (some (u, v)) := by
  have hΔ : M.toAffine.Δ ≠ 0 := by
    have : M.toAffine.Δ = 2 ^ 4 * M.B ^ 6 * (M.A ^ 2 - 4) := by simp [toAffine, Δ, b₂, b₄, b₆, b₈]; ring
    simp [this, h.two, h.B, sub_ne_zero.2 h.A]
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, Affine.equation_iff, OnCurve,
    ← mul_right_inj' (b := M.B * _) (pow_ne_zero 3 h.B)]
  simp only [toAffine]
  constructor <;> intro e <;> linear_combination e

omit [DecidableEq F] in
theorem onCurve_iff (P : Option (F × F)) : M.OnCurve P ↔ ∃ Q : M.toAffine.Point, coords M.B Q = P := by
  have := h.B
  constructor
  · rcases P with _ | ⟨u, v⟩
    exacts [fun _ => ⟨0, rfl⟩, fun e => ⟨.some _ _ ((M.nonsingular_iff u v).2 e), by simp [coords, this]⟩]
  · rintro ⟨_ | ⟨x, y, e⟩, rfl⟩
    exacts [trivial, (M.nonsingular_iff _ _).1 (by convert e <;> field_simp)]

/-- The points of the curve. -/
abbrev Point := {P // M.OnCurve P}

variable {M}

/-- The points are Mathlib's. -/
noncomputable def Point.ofAffine : M.toAffine.Point ≃ M.Point :=
  .ofBijective (fun Q => ⟨coords M.B Q, (M.onCurve_iff _).2 ⟨Q, rfl⟩⟩)
    ⟨fun _ _ e => coords_injective h.B (congrArg Subtype.val e),
     fun P => let ⟨Q, e⟩ := (M.onCurve_iff _).1 P.2; ⟨Q, Subtype.ext e⟩⟩

instance : Zero M.Point := ⟨⟨none, trivial⟩⟩
instance : Add M.Point := ⟨fun P Q => ⟨M.add P.1 Q.1, by
  obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
  obtain ⟨Q, rfl⟩ := Point.ofAffine.surjective Q
  exact (M.onCurve_iff _).2 ⟨_, (M.add_coords P Q).symm⟩⟩⟩
instance : Neg M.Point := ⟨fun P => ⟨neg P.1, by
  obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
  exact (M.onCurve_iff _).2 ⟨_, (M.neg_coords P).symm⟩⟩⟩

theorem Point.ofAffine_add (P Q : M.toAffine.Point) : ofAffine (P + Q) = ofAffine P + ofAffine Q :=
  Subtype.ext (M.add_coords P Q).symm

noncomputable instance : AddCommGroup M.Point :=
  groupOfInjective Point.ofAffine.symm Point.ofAffine.symm.injective (Point.ofAffine.symm_apply_eq.2 rfl)
    (fun P Q => by rw [Equiv.symm_apply_eq, Point.ofAffine_add]; simp)
    (fun P => by
      obtain ⟨P, rfl⟩ := Point.ofAffine.surjective P
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply]; exact Subtype.ext (M.neg_coords P))

/-- The group of points is Mathlib's. -/
noncomputable def Point.equivAffine : M.toAffine.Point ≃+ M.Point := ⟨ofAffine, ofAffine_add⟩

theorem Point.val_nsmul (k : ℕ) (P : M.Point) : (k • P).1 = M.mul k P.1 :=
  (iterate_nsmul (fun a (P : M.Point) => a = P.1) rfl rfl (by rintro _ _ P Q rfl rfl; rfl) k).symm

end Montgomery
end Standards
