import Mathlib
/-!
# Triangles (Section 3.1)

The paper's notation for Mathlib's distinguished triangles, and Fact 3.1 (a) to (c) in that notation. The paper leaves
out the third map of a triangle (`IsTriangle`), and most often names only the three objects (`IsExtension`).
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits Pretriangulated ZeroObject

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D] {X Y Z X' Y' Z' T E E' U V W : C}

/-- Hom(X, Y) = 0. -/
def Orthogonal (X Y : C) : Prop := ∀ f : X ⟶ Y, f = 0

@[inherit_doc] scoped infix:50 (priority := high) " ⟂ " => Orthogonal

theorem Orthogonal.isZero (h : X ⟂ X) : IsZero X := (IsZero.iff_id_eq_zero X).2 (h _)

theorem Orthogonal.congr (h : X ⟂ Y) (e : X ≅ X') (e' : Y ≅ Y') : X' ⟂ Y' := fun f => by
  simpa using h (e.hom ≫ f ≫ e'.inv)

theorem orthogonal_map_iff (F : C ⥤ D) [F.Full] [F.Faithful] : F.obj X ⟂ F.obj Y ↔ X ⟂ Y :=
  F.map_surjective.forall.trans (forall_congr' fun _ => F.map_eq_zero_iff)

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- `f` and `g` are the first two maps of a distinguished triangle. -/
def IsTriangle (f : X ⟶ Y) (g : Y ⟶ Z) : Prop := ∃ h, Triangle.mk f g h ∈ distTriang C

/-- There is a triangle X → E → Y: the object `E` is an extension of `Y` by `X`. -/
def IsExtension (X E Y : C) : Prop := ∃ (f : X ⟶ E) (g : E ⟶ Y), IsTriangle f g

/-! ## Cones and cocones -/

theorem exists_cone (f : X ⟶ Y) : ∃ (Z : C) (g : Y ⟶ Z), IsTriangle f g := distinguished_cocone_triangle f

theorem exists_cocone (g : Y ⟶ Z) : ∃ (X : C) (f : X ⟶ Y), IsTriangle f g := distinguished_cocone_triangle₁ g

namespace IsTriangle
variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem of_distinguished {T : Triangle C} (t : T ∈ distTriang C) : IsTriangle T.mor₁ T.mor₂ := ⟨T.mor₃, t⟩

theorem isExtension (t : IsTriangle f g) : IsExtension X Y Z := ⟨f, g, t⟩

/-- A map to the middle term that vanishes on the last term comes from the first. -/
theorem lift (t : IsTriangle f g) (u : T ⟶ Y) (h : u ≫ g = 0) : ∃ v, u = v ≫ f :=
  t.elim fun _ t => Triangle.coyoneda_exact₂ _ t u h

/-- A map from the middle term that vanishes on the first term comes from the last. -/
theorem descend (t : IsTriangle f g) (u : Y ⟶ T) (h : f ≫ u = 0) : ∃ v, u = g ≫ v :=
  t.elim fun _ t => Triangle.yoneda_exact₂ _ t u h

theorem of_iso (t : IsTriangle f g) {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (e₁ : X ≅ X') (e₂ : Y ≅ Y') (e₃ : Z ≅ Z')
    (left : f ≫ e₂.hom = e₁.hom ≫ f') (right : g ≫ e₃.hom = e₂.hom ≫ g') : IsTriangle f' g' :=
  t.elim fun h t => ⟨e₃.inv ≫ h ≫ e₁.hom⟦1⟧', isomorphic_distinguished _ t _
    (Triangle.isoMk _ _ e₁ e₂ e₃ left right (e₃.hom_inv_id_assoc _).symm).symm⟩

theorem rotate : IsTriangle f g → ∃ h : Z ⟶ X⟦(1 : ℤ)⟧, IsTriangle g h
  | ⟨h, t⟩ => ⟨h, of_distinguished (rot_of_distTriang _ t)⟩

theorem map (t : IsTriangle f g) (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] : IsTriangle (F.map f) (F.map g) :=
  t.elim fun _ t => of_distinguished (F.map_distinguished _ t)

theorem of_map (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] :
    IsTriangle (F.map f) (F.map g) → IsTriangle f g := by
  rintro ⟨h, t⟩
  refine ⟨F.preimage (h ≫ (F.commShiftIso 1).inv.app X), (F.map_distinguished_iff _).1 ?_⟩
  change Triangle.mk (F.map f) (F.map g) (F.map (F.preimage _) ≫ (F.commShiftIso 1).hom.app X) ∈ distTriang D
  simpa using t

/-- The second map of a triangle is an epimorphism, as far as maps to `T` can tell. -/
theorem cancel_epi (t : IsTriangle f g) (orth : X⟦(1 : ℤ)⟧ ⟂ T) {u : Z ⟶ T} (h : g ≫ u = 0) : u = 0 := by
  obtain ⟨_, t⟩ := t.rotate
  obtain ⟨v, rfl⟩ := t.descend u h
  rw [orth v, comp_zero]

/-- The first map of a triangle is a monomorphism, as far as maps from `T` can tell. -/
theorem cancel_mono (t : IsTriangle f g) (orth : T⟦(1 : ℤ)⟧ ⟂ Z) {u : T ⟶ X} (h : u ≫ f = 0) : u = 0 := by
  obtain ⟨δ, t⟩ := t
  obtain ⟨v, hv⟩ : ∃ v, u⟦1⟧' = v ≫ δ := Triangle.coyoneda_exact₁ _ t _ <|
    show u⟦1⟧' ≫ f⟦1⟧' = 0 by rw [← Functor.map_comp, h, Functor.map_zero]
  rw [← (shiftFunctor C (1 : ℤ)).map_eq_zero_iff, hv, orth v, zero_comp]

/-- The octahedral axiom: the cones of `f`, `f ≫ g` and `g` form a triangle. -/
theorem octahedron [IsTriangulated C] {u : Y ⟶ U} {v : Z ⟶ V} {w : Z ⟶ W} :
    IsTriangle f u → IsTriangle (f ≫ g) v → IsTriangle g w → ∃ (a : U ⟶ V) (b : V ⟶ W), IsTriangle a b ∧ v ≫ b = w
  | ⟨_, tf⟩, ⟨_, tfg⟩, ⟨_, tg⟩ =>
    let o := Triangulated.someOctahedron rfl tf tg tfg
    ⟨o.m₁, o.m₃, ⟨_, o.mem⟩, o.comm₃⟩

end IsTriangle

/-! ## Extensions -/

namespace IsExtension

theorem of_distinguished {T : Triangle C} (t : T ∈ distTriang C) : IsExtension T.obj₁ T.obj₂ T.obj₃ :=
  ⟨T.mor₁, T.mor₂, T.mor₃, t⟩

theorem self_zero (X : C) : IsExtension X X 0 := of_distinguished (contractible_distinguished X)

theorem zero_self (X : C) : IsExtension 0 X X := of_distinguished (contractible_distinguished₁ X)

theorem of_biprod (X Y : C) : IsExtension X (X ⊞ Y) Y := of_distinguished (binaryBiproductTriangle_distinguished X Y)

theorem congr (t : IsExtension X E Y) (e₁ : X ≅ X') (e₂ : E ≅ E') (e₃ : Y ≅ Y') : IsExtension X' E' Y' :=
  let ⟨f, g, t⟩ := t
  ⟨e₁.inv ≫ f ≫ e₂.hom, e₂.inv ≫ g ≫ e₃.hom, t.of_iso e₁ e₂ e₃ (by simp) (by simp)⟩

theorem rotate : IsExtension X E Y → IsExtension E Y (X⟦(1 : ℤ)⟧)
  | ⟨_, _, _, t⟩ => of_distinguished (rot_of_distTriang _ t)

theorem invRotate : IsExtension X E Y → IsExtension (Y⟦(-1 : ℤ)⟧) X E
  | ⟨_, _, _, t⟩ => of_distinguished (inv_rot_of_distTriang _ t)

theorem unrotate (t : IsExtension E Y (X⟦(1 : ℤ)⟧)) : IsExtension X E Y :=
  t.invRotate.congr (shiftShiftNeg X 1) (.refl _) (.refl _)

theorem shift (t : IsExtension X E Y) (i : ℤ) : IsExtension (X⟦i⟧) (E⟦i⟧) (Y⟦i⟧) :=
  let ⟨_, _, _, t⟩ := t
  of_distinguished (Triangle.shift_distinguished _ t i)

theorem map (t : IsExtension X E Y) (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    IsExtension (F.obj X) (F.obj E) (F.obj Y) :=
  let ⟨_, _, t⟩ := t
  (t.map F).isExtension

theorem of_map (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] :
    IsExtension (F.obj X) (F.obj E) (F.obj Y) → IsExtension X E Y
  | ⟨f, g, t⟩ => ⟨F.preimage f, F.preimage g, .of_map F (by simpa using t)⟩

/-- If the last term vanishes, the first two are isomorphic. -/
def isoLeft (t : IsExtension X E Y) (zero : IsZero Y) : X ≅ E := Nonempty.some <|
  let ⟨f, _, _, t⟩ := t
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ t).1 zero
  ⟨asIso f⟩

/-- If the first term vanishes, the last two are isomorphic. -/
def isoRight (t : IsExtension X E Y) (zero : IsZero X) : E ≅ Y := t.rotate.isoLeft (Functor.map_isZero _ zero)

theorem isZero (t : IsExtension X E Y) (hX : IsZero X) (hY : IsZero Y) : IsZero E := hY.of_iso (t.isoRight hX)

theorem orthogonal_left : IsExtension X E Y → X ⟂ T → Y ⟂ T → E ⟂ T := by
  rintro ⟨f, g, t⟩ hX hY u
  obtain ⟨v, rfl⟩ := t.descend u (hX _)
  rw [hY v, comp_zero]

theorem orthogonal_right : IsExtension X E Y → T ⟂ X → T ⟂ Y → T ⟂ E := by
  rintro ⟨f, g, t⟩ hX hY u
  obtain ⟨v, rfl⟩ := t.lift u (hY _)
  rw [hX v, zero_comp]

/-- A direct sum of two triangles is a triangle. -/
protected theorem biprod : IsExtension X E Y → IsExtension X' E' Y' → IsExtension (X ⊞ X') (E ⊞ E') (Y ⊞ Y') := by
  rintro ⟨f, g, h, t⟩ ⟨f', g', h', t'⟩
  let pair (A : Bool → C) : ∏ᶜ A ≅ A false ⊞ A true :=
    { hom := biprod.lift (Pi.π A false) (Pi.π A true)
      inv := Pi.lift fun | false => biprod.fst | true => biprod.snd
      hom_inv_id := by ext (_ | _) <;> simp }
  let T (b : Bool) : Triangle C := cond b (.mk f' g' h') (.mk f g h)
  have product := productTriangle_distinguished T (Bool.forall_bool.2 ⟨t, t'⟩)
  exact (of_distinguished product).congr (pair (T · |>.obj₁)) (pair (T · |>.obj₂)) (pair (T · |>.obj₃))

variable [IsTriangulated C]

/-- (X * Y) * Z ⊆ X * (Y * Z). -/
theorem regroup_right : IsExtension X U Y → IsExtension U E Z → ∃ V, IsExtension X E V ∧ IsExtension Y V Z := by
  rintro ⟨f, _, tf⟩ ⟨g, _, tg⟩
  obtain ⟨V, _, tfg⟩ := exists_cone (f ≫ g)
  obtain ⟨_, _, t, -⟩ := tf.octahedron tfg tg
  exact ⟨V, tfg.isExtension, t.isExtension⟩

/-- X * (Y * Z) ⊆ (X * Y) * Z. -/
theorem regroup_left : IsExtension X E V → IsExtension Y V Z → ∃ U, IsExtension X U Y ∧ IsExtension U E Z := by
  rintro ⟨_, f, _, tf⟩ ⟨_, g, _, tg⟩
  obtain ⟨U, _, _, tfg⟩ := exists_cocone (f ≫ g)
  exact ⟨U, ⟨_, _, _, (Triangulated.someOctahedron' rfl tf tg tfg).mem⟩, _, _, _, tfg⟩

end IsExtension

/-! ## Additive functions -/

/-- A function on objects that is additive on triangles. -/
def IsAdditive {G : Type*} [AddCommGroup G] (χ : C → G) : Prop := ∀ ⦃X E Y⦄, IsExtension X E Y → χ E = χ X + χ Y

namespace IsAdditive
variable {G : Type*} [AddCommGroup G] {χ : C → G} (additive : IsAdditive χ)
include additive

theorem eq_zero (zero : IsZero X) : χ X = 0 := by
  simpa using additive ((IsExtension.self_zero X).congr (.refl _) (.refl _) zero.isoZero.symm)

theorem congr (e : X ≅ Y) : χ X = χ Y := by
  rw [additive ((IsExtension.self_zero X).congr (.refl _) e (.refl _)), additive.eq_zero (isZero_zero C), add_zero]

theorem map_shift (X : C) : χ (X⟦(1 : ℤ)⟧) = -χ X :=
  eq_neg_of_add_eq_zero_right (by rw [← additive (IsExtension.self_zero X).rotate, additive.eq_zero (isZero_zero C)])

end IsAdditive

end FourierGrowth
