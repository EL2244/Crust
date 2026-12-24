import OneWayActions.Definitions.LinearGroups
import Shared.Algebra.Fields.Defs

/-!
# A linear group over a field with at least three elements

The orbits of our action will be told apart by a determinant, so over `𝔽₂` there would be only one. In that case we work
with `SLₘ(4)`, which lies in `SLₙ(2)` for `m = n / 2`, and induce the action from there.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix MatrixGroups
open Fintype (card)

/-- A copy of `Eᵐ` in `Fⁿ`, with a projection onto it. -/
structure Copy (E F : Type) [Field E] [Field F] [Algebra F E] (m n : ℕ) where
  incl : (Fin m → E) →ₗ[F] Fin n → F
  proj : (Fin n → F) →ₗ[F] Fin m → E
  proj_incl : ∀ u, proj (incl u) = u

namespace Copy
variable {E F : Type} [Field E] [Field F] [Algebra F E] {m n : ℕ} (C : Copy E F m n)

/-- The matrix that acts as `g` on the copy, and fixes the kernel of the projection. -/
def extend (g : Matrix (Fin m) (Fin m) E) : Matrix (Fin n) (Fin n) F :=
  1 + LinearMap.toMatrix' (C.incl ∘ₗ (g - 1).mulVecLin.restrictScalars F ∘ₗ C.proj)

theorem extend_mulVec (g : Matrix (Fin m) (Fin m) E) (v : Fin n → F) :
    C.extend g *ᵥ v = v + C.incl (g *ᵥ C.proj v - C.proj v) := by
  rw [extend, add_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
  exact congrArg (v + C.incl ·) ((sub_mulVec g 1 _).trans (by rw [one_mulVec]))

/-- The resulting embedding of `GLₘ(E)` in `GLₙ(F)`. -/
def embed : GL (Fin m) E →* GL (Fin n) F :=
  Units.map
    { toFun := C.extend
      map_one' := ext_iff_mulVec.2 fun v => by simp [extend_mulVec]
      map_mul' g h := ext_iff_mulVec.2 fun v => by
        simp only [← mulVec_mulVec, extend_mulVec, map_add, map_sub, C.proj_incl, add_sub_cancel]
        abel }

theorem embed_mulVec (g : GL (Fin m) E) (v : Fin n → F) :
    (C.embed g).val *ᵥ v = v + C.incl (g.val *ᵥ C.proj v - C.proj v) :=
  C.extend_mulVec g v

theorem embed_injective : Function.Injective C.embed := fun g h eq =>
  Units.ext <| ext_iff_mulVec.2 fun u => by
    simpa [embed_mulVec, C.proj_incl] using congrArg (fun x : GL (Fin n) F => C.proj (x.val *ᵥ C.incl u)) eq

/-- The same copy in another basis. -/
def conj (t : GL (Fin n) F) : Copy E F m n where
  incl := t.val.mulVecLin ∘ₗ C.incl
  proj := C.proj ∘ₗ t⁻¹.val.mulVecLin
  proj_incl u := by simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec, C.proj_incl]

theorem embed_conj (t : GL (Fin n) F) (g : GL (Fin m) E) : (C.conj t).embed g = t * C.embed g * t⁻¹ :=
  Units.ext <| ext_iff_mulVec.2 fun v => by
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, embed_mulVec, embed_mulVec, mulVec_add,
      mulVec_mulVec, Units.mul_inv, one_mulVec]
    rfl

/-- There is a copy whenever the dimensions allow it. -/
theorem nonempty [Finite E] (room : m * Module.finrank F E ≤ n) : Nonempty (Copy E F m n) := by
  have split : ((Fin m → E) × (Fin (n - m * Module.finrank F E) → F)) ≃ₗ[F] Fin n → F :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [Module.finrank_pi_fintype] using Nat.add_sub_cancel' room)
  exact ⟨split.toLinearMap ∘ₗ LinearMap.inl F _ _, LinearMap.fst F _ _ ∘ₗ split.symm.toLinearMap, by simp⟩

/-- The embedding takes `SLₘ(E)` into `SLₙ(F)`. -/
def IsSpecial : Prop := ∀ g : SL(m, E), (C.embed g).val.det = 1

end Copy

/-- `E` is `F` itself or its quadratic extension, it has at least three elements, and for every `n` there is a copy of
`SLₘ(E)` in `SLₙ(F)`, where `m = n / e`. -/
structure SpecialCopies (E F : Type) [Field E] [Fintype E] [Field F] [Fintype F] [Algebra F E] (e : ℕ) where
  degree : e = 1 ∨ e = 2
  card_eq : card E = card F ^ e
  three_le : 3 ≤ card E
  copy : ∀ n, Copy E F (n / e) n
  special : ∀ n, (copy n).IsSpecial

variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] [Algebra F E] {e : ℕ}

/-- The embedding of `SLₘ(E)` in `SLₙ(F)`. -/
def SpecialCopies.embed (C : SpecialCopies E F e) (n : ℕ) : SL(n / e, E) →* SL(n, F) :=
  .mk' (fun g => ⟨(C.copy n).embed g, C.special n g⟩) fun g h =>
    Subtype.ext (congrArg Units.val (((C.copy n).embed.comp SpecialLinearGroup.toGL).map_mul g h))

theorem SpecialCopies.toGL_embed (C : SpecialCopies E F e) {n : ℕ} (g : SL(n / e, E)) :
    (C.embed n g).toGL = (C.copy n).embed g :=
  Units.ext rfl

theorem SpecialCopies.embed_injective (C : SpecialCopies E F e) (n : ℕ) : Function.Injective (C.embed n) := fun g h eq =>
  SpecialLinearGroup.toGL_injective <| (C.copy n).embed_injective <| by rw [← C.toGL_embed, eq, C.toGL_embed]

/-- A field with three elements or more will do as it is. -/
theorem specialCopies_self (three : 3 ≤ card F) : Nonempty (SpecialCopies F F 1) := by
  have whole (n : ℕ) : ∃ C : Copy F F (n / 1) n, C.IsSpecial := by
    rw [Nat.div_one]
    let C : Copy F F n n := ⟨LinearMap.id, LinearMap.id, fun _ => rfl⟩
    have same (g : GL (Fin n) F) : C.embed g = g :=
      Units.ext (ext_iff_mulVec.2 fun v => (C.embed_mulVec g v).trans (add_sub_cancel v _))
    exact ⟨C, fun g => (same g).symm ▸ g.det_coe⟩
  choose copy special using whole
  exact ⟨.inl rfl, (pow_one _).symm, three, copy, special⟩

/-- Over `𝔽₂` every invertible matrix has determinant 1, so any copy of `𝔽₄ᵐ` will do. -/
theorem specialCopies_extension (two : card F = 2) : Nonempty (SpecialCopies (FiniteField.ExtensionOfDegree F 2) F 2) := by
  classical
  have four := FiniteField.card_extension F (n := 2) two_ne_zero
  have : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_units, two])
  have copies (n : ℕ) : Nonempty (Copy (FiniteField.ExtensionOfDegree F 2) F (n / 2) n) :=
    Copy.nonempty (by rw [FiniteField.finrank_extensionOfDegree F two_ne_zero]; omega)
  exact ⟨.inr rfl, four, by simp [four, two], fun n => (copies n).some,
    fun _ _ => (isUnits_det_units _).eq_one⟩

variable (F) in
theorem exists_specialCopies :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E) (e : ℕ), Nonempty (SpecialCopies E F e) := by
  have := Fintype.one_lt_card (α := F)
  obtain three | two : 3 ≤ card F ∨ card F = 2 := by omega
  · exact ⟨_, _, _, _, _, specialCopies_self three⟩
  · exact ⟨_, _, _, _, _, specialCopies_extension two⟩

end OneWayActions.LinearGroups
