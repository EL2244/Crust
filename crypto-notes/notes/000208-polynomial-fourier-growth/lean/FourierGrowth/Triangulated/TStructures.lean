import FourierGrowth.Triangulated.Classes
/-!
# t-structures (Section 3.2)

A t-structure cuts every object into a part of high phase and a part of low phase. The paper gives it by the pair of
these two classes, which are D^{≤0} and D^{≥1} of one of Mathlib's t-structures.
-/
namespace FourierGrowth
open CategoryTheory Limits Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y E X' Y' : C} {U V U' V' : ObjectProperty C}

/-- **Lemma 3.3 (b).** The truncations are unique. -/
theorem IsExtension.truncation_unique (t : IsExtension X E Y) (t' : IsExtension X' E Y') {τ : TStructure C} {ν : ℤ}
    (hX : τ.IsLE X ν) (hY : τ.IsGE Y (ν + 1)) (hX' : τ.IsLE X' ν) (hY' : τ.IsGE Y' (ν + 1)) :
    Nonempty ((X ≅ X') × (Y ≅ Y')) := by
  obtain ⟨_, _, _, t⟩ := t
  obtain ⟨_, _, _, t'⟩ := t'
  obtain ⟨e, -⟩ := τ.triangle_iso_exists t t' (.refl E) ν (ν + 1) hX hY hX' hY'
  exact ⟨Pretriangulated.Triangle.π₁.mapIso e, Pretriangulated.Triangle.π₃.mapIso e⟩

/-- The pair (U, V) is a t-structure. We call the objects of `U` high, and those of `V` low. -/
def IsTStructure (U V : ObjectProperty C) : Prop := ∃ τ : TStructure C, τ.le 0 = U ∧ τ.ge 1 = V

namespace IsTStructure

/-- The conditions of **Definition 3.2**. The fourth, V[-1] ⊆ V, follows from these. -/
theorem mk [ExtClosed U] [ExtClosed V] (shift : ∀ {X}, U X → U (X⟦(1 : ℤ)⟧))
    (orthogonal : ∀ {X Y}, U X → V Y → X ⟂ Y) (truncate : ∀ E, ∃ X Y, IsExtension X E Y ∧ U X ∧ V Y) :
    IsTStructure U V := by
  have : U.IsClosedUnderIsomorphisms := ⟨ExtClosed.congr U⟩
  have : V.IsClosedUnderIsomorphisms := ⟨ExtClosed.congr V⟩
  have unshift : V ≤ V.shift (-1 : ℤ) := fun E hE => by
    obtain ⟨X, Y, ⟨f, g, t⟩, hX, hY⟩ := truncate (E⟦(-1 : ℤ)⟧)
    have apart := (orthogonal_map_iff _).1 ((orthogonal (shift hX) hE).congr (.refl _) (shiftNegShift E (1 : ℤ)).symm)
    have zero := (IsZero.iff_id_eq_zero X).2 (t.cancel_mono (orthogonal (shift hX) hY) (apart _))
    exact ExtClosed.congr V (t.isExtension.isoRight zero).symm hY
  refine ⟨{
    le n := U.shift n
    ge n := V.shift (n - 1)
    le_shift n a n' h X := U.prop_of_iso ((shiftFunctorAdd' C a n' n h).app X)
    ge_shift n a n' h X := V.prop_of_iso ((shiftFunctorAdd' C a (n' - 1) (n - 1) (by omega)).app X)
    zero' _ _ f := by simpa using fun hX hY => orthogonal hX hY f
    le_zero_le := (U.shift_zero ℤ).trans_le fun _ => shift
    ge_one_le := by simpa using unshift
    exists_triangle_zero_one E :=
      let ⟨X, Y, t, hX, hY⟩ := truncate E
      ⟨X, Y, by simpa, by simpa, t⟩ }, U.shift_zero ℤ, V.shift_zero ℤ⟩

variable (τ : IsTStructure U V)
include τ

theorem orthogonal (hX : U X) (hY : V Y) : X ⟂ Y := by
  obtain ⟨τ, rfl, rfl⟩ := τ
  exact fun f => τ.zero' f hX hY

theorem truncate (E : C) : ∃ X Y, IsExtension X E Y ∧ U X ∧ V Y := by
  obtain ⟨τ, rfl, rfl⟩ := τ
  obtain ⟨X, Y, hX, hY, t⟩ := τ.exists_triangle_zero_one E
  exact ⟨X, Y, t, hX, hY⟩

/-- **Lemma 3.3 (a).** Only zero is both high and low, and each of the two classes determines the other. -/
theorem isZero (high : U E) (low : V E) : IsZero E := (τ.orthogonal high low).isZero

theorem high_of_orthogonal (orth : ∀ Y, V Y → E ⟂ Y) : U E := by
  obtain ⟨τ, rfl, rfl⟩ := τ
  exact ((τ.isLE_iff_orthogonal 0 1 rfl E).2 fun Y f hY => orth Y hY.ge f).le

theorem low_of_orthogonal (orth : ∀ X, U X → X ⟂ E) : V E := by
  obtain ⟨τ, rfl, rfl⟩ := τ
  exact ((τ.isGE_iff_orthogonal 0 1 rfl E).2 fun X f hX => orth X hX.le f).ge

theorem extClosed_high : ExtClosed U := by
  obtain ⟨τ, rfl, rfl⟩ := τ
  exact ⟨fun zero => (τ.isLE_of_isZero zero 0).le, fun ⟨_, _, _, t⟩ hX hY => (τ.isLE₂ _ t 0 ⟨hX⟩ ⟨hY⟩).le⟩

theorem extClosed_low : ExtClosed V := by
  obtain ⟨τ, rfl, rfl⟩ := τ
  exact ⟨fun zero => (τ.isGE_of_isZero zero 1).ge, fun ⟨_, _, _, t⟩ hX hY => (τ.isGE₂ _ t 1 ⟨hX⟩ ⟨hY⟩).ge⟩

/-- The cone of a map between high objects is high. With the next lemma, this gives **Lemma 3.3 (c)**. -/
theorem cone_high (t : IsExtension X E Y) (hX : U X) (hE : U E) : U Y := by
  refine τ.extClosed_high.extension t.rotate hE ?_
  obtain ⟨τ, rfl, rfl⟩ := τ
  exact τ.le_shift 1 1 0 rfl X (τ.le_zero_le X hX)

/-- The cocone of a map between low objects is low. -/
theorem cocone_low (t : IsExtension X E Y) (hE : V E) (hY : V Y) : V X := by
  refine τ.extClosed_low.extension t.invRotate ?_ hE
  obtain ⟨τ, rfl, rfl⟩ := τ
  exact τ.ge_shift 0 (-1) 1 rfl Y (τ.ge_one_le Y hY)

/-- **Lemma 3.3 (b)**, for the first truncation. -/
noncomputable def truncationIso (t : IsExtension X E Y) (t' : IsExtension X' E Y') (hX : U X) (hY : V Y) (hX' : U X')
    (hY' : V Y') : X ≅ X' := Nonempty.some <| by
  obtain ⟨τ, rfl, rfl⟩ := τ
  exact (t.truncation_unique t' ⟨hX⟩ ⟨hY⟩ ⟨hX'⟩ ⟨hY'⟩).map (·.1)

/-- A high object is its own first truncation. -/
noncomputable def isoOfHigh (t : IsExtension X E Y) (hX : U X) (hY : V Y) (hE : U E) : X ≅ E :=
  t.isoLeft (τ.isZero (τ.cone_high t hX hE) hY)

/-- A low object is its own second truncation. -/
noncomputable def isoOfLow (t : IsExtension X E Y) (hX : U X) (hY : V Y) (hE : V E) : E ≅ Y :=
  t.isoRight (τ.isZero hX (τ.cocone_low t hE hY))

end IsTStructure

/-! ## A t-structure for every phase -/

open Real

variable (C) in
/-- A t-structure for every real number `b`, which separates the phases above `b` from those up to `b`. The shift is a
half turn, and the phases of each object are bounded. -/
structure Cuts where
  /-- The objects with phases > b. -/
  above : ℝ → ObjectProperty C
  /-- The objects with phases ≤ b. -/
  atMost : ℝ → ObjectProperty C
  cut : ∀ b, IsTStructure (above b) (atMost b)
  above_mono : ∀ {a b E}, above b E → a ≤ b → above a E
  shift_above : ∀ {b E}, above b E → above (b + π) (E⟦(1 : ℤ)⟧)
  shift_atMost : ∀ {b E}, atMost b E → atMost (b + π) (E⟦(1 : ℤ)⟧)
  bounded : ∀ E, ∃ a b, above a E ∧ atMost b E

namespace Cuts
variable (Q : Cuts C) {a a' b b' α : ℝ} {σ : C ⥤ C}

instance : ExtClosed (Q.above b) := (Q.cut b).extClosed_high
instance : ExtClosed (Q.atMost b) := (Q.cut b).extClosed_low

/-- The phases of `E` lie in (a, b]. -/
structure Between (a b : ℝ) (E : C) : Prop where
  above : Q.above a E
  atMost : Q.atMost b E

instance : ExtClosed (Q.Between a b) where
  zero zero := ⟨ExtClosed.zero _ zero, ExtClosed.zero _ zero⟩
  extension t hX hY := ⟨ExtClosed.extension _ t hX.above hY.above, ExtClosed.extension _ t hX.atMost hY.atMost⟩

/-- The functor `σ` adds `α` to all phases. -/
structure TurnedBy (σ : C ⥤ C) (α : ℝ) : Prop where
  above : ∀ {b E}, Q.above (b + α) (σ.obj E) ↔ Q.above b E
  atMost : ∀ {b E}, Q.atMost (b + α) (σ.obj E) ↔ Q.atMost b E

theorem atMost_mono (hE : Q.atMost a E) (le : a ≤ b) : Q.atMost b E :=
  (Q.cut b).low_of_orthogonal fun _ hX => (Q.cut a).orthogonal (Q.above_mono hX le) hE

/-- In a triangle X → E → Y, the object `Y` is an extension of X[1] by `E`. -/
theorem cone_above (t : IsExtension X E Y) (hX : Q.above a' X) (hE : Q.above a E) (le : a ≤ a' + π) : Q.above a Y :=
  ExtClosed.extension _ t.rotate hE (Q.above_mono (Q.shift_above hX) le)

theorem truncate_atMost (hE : Q.atMost b E) (le : a ≤ b) :
    ∃ X Y, IsExtension X E Y ∧ Q.Between a b X ∧ Q.atMost a Y := by
  obtain ⟨X, Y, t, hX, hY⟩ := (Q.cut a).truncate E
  exact ⟨X, Y, t, ⟨hX, (Q.cut b).cocone_low t hE (Q.atMost_mono hY le)⟩, hY⟩

variable {Q}

/-- An object with phases in (a, b] is cut at `φ` into parts with phases in (φ, b] and in (a, φ]. -/
theorem Between.truncate (hE : Q.Between a b E) {φ : ℝ} (lower : a ≤ φ) (upper : φ ≤ b) :
    ∃ X Y, IsExtension X E Y ∧ Q.Between φ b X ∧ Q.Between a φ Y := by
  obtain ⟨X, Y, t, hX, hY⟩ := Q.truncate_atMost hE.atMost upper
  exact ⟨X, Y, t, hX, (Q.cut a).cone_high t (Q.above_mono hX.above lower) hE.above, hY⟩

theorem TurnedBy.of_maps (symmetry : IsSymmetry σ) (above : ∀ {b E}, Q.above b E → Q.above (b + α) (σ.obj E))
    (atMost : ∀ {b E}, Q.atMost b E → Q.atMost (b + α) (σ.obj E)) : Q.TurnedBy σ α where
  above := ⟨fun h => (Q.cut _).high_of_orthogonal fun _ hY =>
    symmetry.orthogonal.1 ((Q.cut _).orthogonal h (atMost hY)), above⟩
  atMost := ⟨fun h => (Q.cut _).low_of_orthogonal fun _ hX =>
    symmetry.orthogonal.1 ((Q.cut _).orthogonal (above hX) h), atMost⟩

theorem TurnedBy.of_atMost (symmetry : IsSymmetry σ) (atMost : ∀ {b E}, Q.atMost (b + α) (σ.obj E) ↔ Q.atMost b E) :
    Q.TurnedBy σ α := by
  refine .of_maps symmetry (fun hE => (Q.cut _).high_of_orthogonal fun Y hY => ?_) atMost.2
  obtain ⟨Y, ⟨e⟩⟩ := symmetry.surjective Y
  exact (symmetry.orthogonal.2 ((Q.cut _).orthogonal hE (atMost.1 (ExtClosed.congr _ e.symm hY)))).congr (.refl _) e

variable (Q)

theorem shift_turns : Q.TurnedBy (shiftFunctor C (1 : ℤ)) π := .of_maps isSymmetry_shift Q.shift_above Q.shift_atMost

/-- In a triangle X → E → Y, the object X[1] is an extension of E[1] by `Y`. -/
theorem cocone_atMost (t : IsExtension X E Y) (hE : Q.atMost b E) (hY : Q.atMost b' Y) (le : b' ≤ b + π) :
    Q.atMost b X :=
  Q.shift_turns.atMost.1 (ExtClosed.extension _ t.rotate.rotate (Q.atMost_mono hY le) (Q.shift_atMost hE))

end Cuts

end FourierGrowth
