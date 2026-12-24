import FourierGrowth.Triangulated.Filtrations
import FourierGrowth.Triangulated.TStructures
/-!
# Slicings (Definition 3.5 and Lemma 3.6)

A slicing singles out the semistable objects and gives each a phase. Maps never lower the phase, and every object is
built from semistable pieces of decreasing phase. So every object can be cut at every phase.
-/
namespace FourierGrowth
open CategoryTheory Limits Real Set

variable {C D : Type*}
  [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

variable (C) in
/-- **Definition 3.5.** The class `semistable φ` is the paper's P(φ), which includes zero. -/
structure Slicing where
  semistable : ℝ → ObjectProperty C
  [extClosed : ∀ φ, ExtClosed (semistable φ)]
  shift_mem : ∀ {φ E}, semistable φ E → semistable (φ + π) (E⟦(1 : ℤ)⟧)
  orthogonal : ∀ {φ ψ X Y}, ψ < φ → semistable φ X → semistable ψ Y → X ⟂ Y
  filtration : ∀ E, HasFiltration semistable univ E

attribute [instance] Slicing.extClosed

namespace Slicing
variable (P : Slicing C) {I J U L : Set ℝ} {φ a b α : ℝ} {X Y E : C}

/-- P(I): the objects that are built from pieces with phases in `I`. -/
def within (I : Set ℝ) : ObjectProperty C := extClosure fun E => ∃ φ ∈ I, P.semistable φ E

instance : ExtClosed (P.within I) := inferInstanceAs (ExtClosed (extClosure _))

theorem mem_within (hE : P.semistable φ E) (mem : φ ∈ I) : P.within I E := extClosure.basic ⟨φ, mem, hE⟩

/-- What holds for the pieces and is closed under extensions holds for the object. -/
theorem within_le (𝒳 : ObjectProperty C) [ExtClosed 𝒳] (pieces : ∀ φ ∈ I, ∀ X, P.semistable φ X → 𝒳 X)
    (hE : P.within I E) : 𝒳 E :=
  extClosure_le 𝒳 (fun X ⟨φ, mem, hX⟩ => pieces φ mem X hX) hE

theorem within_mono (hE : P.within I E) (sub : I ⊆ J) : P.within J E :=
  P.within_le _ (fun _ mem _ hX => P.mem_within hX (sub mem)) hE

/-- To find the phases of F(E), it is enough to look at the pieces of `E`. -/
theorem map_within (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {𝒳 : ObjectProperty D} [ExtClosed 𝒳]
    (hE : P.within I E) (pieces : ∀ φ ∈ I, ∀ X, P.semistable φ X → 𝒳 (F.obj X)) : 𝒳 (F.obj E) :=
  P.within_le (𝒳.inverseImage F) pieces hE

/-- A symmetry that turns all pieces by `α` turns all objects by `α`. -/
theorem turn_within {σ : C ⥤ C} (symmetry : IsSymmetry σ)
    (turns : ∀ {φ E}, P.semistable φ E → P.semistable (φ + α) (σ.obj E)) (hE : P.within I E)
    (maps : ∀ φ ∈ I, φ + α ∈ J) : P.within J (σ.obj E) :=
  symmetry.extClosure (fun _ ⟨φ, mem, hX⟩ => ⟨φ + α, maps φ mem, turns hX⟩) hE

theorem shift_within (hE : P.within I E) (maps : ∀ φ ∈ I, φ + π ∈ J) : P.within J (E⟦(1 : ℤ)⟧) :=
  P.turn_within isSymmetry_shift P.shift_mem hE maps

theorem orthogonal_within (hX : P.within I X) (hY : P.within J Y) (apart : ∀ φ ∈ I, ∀ ψ ∈ J, ψ < φ) : X ⟂ Y :=
  orthogonal_extClosure (fun _ _ ⟨φ, hφ, hX⟩ ⟨ψ, hψ, hY⟩ => P.orthogonal (apart φ hφ ψ hψ) hX hY) hX hY

theorem within_of_factors : ∀ {l : List ℝ} {E : C}, HasFactors P.semistable l E → (∀ φ ∈ l, φ ∈ I) → P.within I E
  | [], _, zero, _ => ExtClosed.zero _ zero
  | φ :: _, _, ⟨_, _, t, hX, hY⟩, mem => ExtClosed.extension _ t (P.mem_within hX (mem φ List.mem_cons_self))
    (within_of_factors hY fun ψ h => mem ψ (List.mem_cons_of_mem _ h))

/-- Induction on the Harder–Narasimhan filtration: take off the piece of highest phase. -/
theorem induction_on_pieces {motive : C → Prop} (zero : ∀ E, IsZero E → motive E)
    (top : ∀ φ X E Y, IsExtension X E Y → P.semistable φ X → P.within (Iio φ) Y → motive Y → motive E) (E : C) :
    motive E := by
  obtain ⟨l, sorted, -, factors⟩ := P.filtration E
  induction sorted generalizing E with
  | nil => exact zero E factors
  | cons below _ ih =>
    obtain ⟨X, Y, t, hX, hY⟩ := factors
    exact top _ X E Y t hX (P.within_of_factors hY below) (ih Y hY)

/-! ## Cutting at a phase -/

variable [IsTriangulated C]

theorem exists_truncation (upper : IsUpperSet U) (cover : ∀ φ ∉ U, φ ∈ L) (E : C) :
    ∃ X Y, IsExtension X E Y ∧ P.within U X ∧ P.within L Y := by
  have of_low {E} (hE : P.within L E) : ∃ X Y, IsExtension X E Y ∧ P.within U X ∧ P.within L Y :=
    ⟨_, E, .zero_self E, ExtClosed.zero _ (isZero_zero C), hE⟩
  induction E using P.induction_on_pieces with
  | zero E zero => exact of_low (ExtClosed.zero _ zero)
  | top φ X E Y t hX hY ih =>
    by_cases mem : φ ∈ U
    · obtain ⟨A, B, t', hA, hB⟩ := ih
      obtain ⟨V, tV, tB⟩ := t.regroup_left t'
      exact ⟨V, B, tB, ExtClosed.extension _ tV (P.mem_within hX mem) hA, hB⟩
    · exact of_low <| ExtClosed.extension _ t (P.mem_within hX (cover φ mem)) <|
        P.within_mono hY fun ψ lt => cover ψ fun h => mem (upper (le_of_lt lt) h)

/-- **Lemma 3.6 (a).** The t-structure (P(> b), P(≤ b)). -/
theorem cutAbove (b : ℝ) : IsTStructure (P.within (Ioi b)) (P.within (Iic b)) :=
  .mk (fun h => P.shift_within h fun _ lt => lt_add_of_lt_of_pos lt pi_pos)
    (fun hX hY => P.orthogonal_within hX hY fun _ hφ _ hψ => lt_of_le_of_lt hψ hφ)
    (P.exists_truncation (isUpperSet_Ioi b) (by simp))

/-- **Lemma 3.6 (a).** The t-structure (P(≥ a), P(< a)). -/
theorem cutBelow (a : ℝ) : IsTStructure (P.within (Ici a)) (P.within (Iio a)) :=
  .mk (fun h => P.shift_within h fun _ le => le_add_of_le_of_nonneg le pi_pos.le)
    (fun hX hY => P.orthogonal_within hX hY fun _ hφ _ hψ => lt_of_lt_of_le hψ hφ)
    (P.exists_truncation (isUpperSet_Ici a) (by simp))

/-- The cuts of a slicing. -/
def cuts : Cuts C where
  above b := P.within (Ioi b)
  atMost b := P.within (Iic b)
  cut := P.cutAbove
  above_mono h le := P.within_mono h (Ioi_subset_Ioi le)
  shift_above h := P.shift_within h (by simp)
  shift_atMost h := P.shift_within h (by simp)
  bounded E := by
    obtain ⟨l, -, -, factors⟩ := P.filtration E
    obtain ⟨a, lower⟩ := l.finite_toSet.bddBelow
    obtain ⟨b, upper⟩ := l.finite_toSet.bddAbove
    exact ⟨a - 1, b, P.within_of_factors factors fun _ h => (sub_one_lt a).trans_le (lower h),
      P.within_of_factors factors upper⟩

/-! ## Intersections (Lemma 3.6 (c)) -/

/-- An upper and a lower bound on the phases of an object can be combined. -/
theorem hasFiltration_inter (upper : IsUpperSet U) (lower : IsLowerSet L) (hU : P.within U E) (hL : P.within L E) :
    HasFiltration P.semistable (U ∩ L) E := by
  induction E using P.induction_on_pieces generalizing L with
  | zero E zero => exact .zero zero
  | top φ X E Y t hX hY ih =>
    by_cases mem : φ ∈ U
    · have Y_high : P.within U Y := ExtClosed.extension _ t.rotate hU <|
        P.mem_within (P.shift_mem hX) (upper (by linarith [pi_pos]) mem)
      by_cases low : φ ∈ L
      · refine ((HasFiltration.single (I := {φ}) hX rfl).append t (ih (isLowerSet_Iio φ) Y_high hY)
          fun _ eq _ h => eq ▸ h.2).mono ?_
        rintro ψ (rfl | h)
        exacts [⟨mem, low⟩, ⟨h.1, lower (le_of_lt h.2) low⟩]
      · -- The top piece is too high, so it vanishes.
        have iso : E ≅ Y := (P.cutBelow φ).isoOfLow t (P.mem_within hX (le_refl φ)) hY
          (P.within_mono hL fun _ h => not_le.1 fun le => low (lower le h))
        exact (ih lower Y_high (ExtClosed.congr _ iso hL)).congr iso.symm
    · -- Even the top piece is too low, so the object vanishes.
      have low : P.within (Iic φ) E :=
        ExtClosed.extension _ t (P.mem_within hX (le_refl φ)) (P.within_mono hY Iio_subset_Iic_self)
      exact .zero <| Orthogonal.isZero <| P.orthogonal_within hU low fun χ hχ ψ hψ =>
        not_le.1 fun le => mem (upper (le.trans hψ) hχ)

/-- For an interval I, the class P(I) is the paper's: the pieces can be put in the order of decreasing phase. -/
theorem within_iff (interval : I.OrdConnected) : P.within I E ↔ HasFiltration P.semistable I E := by
  refine ⟨fun h => ?_, fun ⟨_, _, mem, factors⟩ => P.within_of_factors factors mem⟩
  rw [← interval.upperClosure_inter_lowerClosure]
  exact P.hasFiltration_inter (upperClosure I).upper (lowerClosure I).lower
    (P.within_mono h subset_upperClosure) (P.within_mono h subset_lowerClosure)

theorem within_inter (upper : IsUpperSet U) (hU : P.within U E) (hb : P.within (Iic b) E) :
    P.within (U ∩ Iic b) E :=
  have ⟨_, _, mem, factors⟩ := P.hasFiltration_inter upper (isLowerSet_Iic b) hU hb
  P.within_of_factors factors mem

theorem within_Icc (ha : P.within (Ici a) E) (hb : P.within (Iic b) E) : P.within (Icc a b) E :=
  P.within_inter (isUpperSet_Ici a) ha hb

theorem between_iff : P.cuts.Between a b E ↔ P.within (Ioc a b) E :=
  ⟨fun h => P.within_inter (isUpperSet_Ioi a) h.above h.atMost,
    fun h => ⟨P.within_mono h fun _ mem => mem.1, P.within_mono h fun _ mem => mem.2⟩⟩

/-- An object whose phases are at most `φ`, but above every smaller number, is semistable. -/
theorem semistable_of_cuts (above : ∀ b < φ, P.cuts.above b E) (atMost : P.cuts.atMost φ E) :
    P.semistable φ E := by
  have atLeast : P.within (Ici φ) E := (P.cutBelow φ).high_of_orthogonal fun _ =>
    P.within_le (Orthogonal E) fun ψ lt _ hY =>
      (P.cutAbove ψ).orthogonal (above ψ lt) (P.mem_within hY (le_refl ψ))
  exact P.within_le (I := Icc φ φ) _ (fun ψ mem _ hX => le_antisymm mem.2 mem.1 ▸ hX) (P.within_Icc atLeast atMost)

/-- A symmetry that maps each P(φ) into P(φ + α) maps it onto that class. -/
theorem turn_iff {σ : C ⥤ C} (symmetry : IsSymmetry σ)
    (turns : ∀ {φ E}, P.semistable φ E → P.semistable (φ + α) (σ.obj E)) :
    P.semistable (φ + α) (σ.obj E) ↔ P.semistable φ E := by
  have cuts : P.cuts.TurnedBy σ α := .of_maps symmetry (fun h => P.turn_within symmetry turns h (by simp))
    fun h => P.turn_within symmetry turns h (by simp)
  exact ⟨fun h => P.semistable_of_cuts (fun b lt => cuts.above.1 (P.mem_within h (show b + α < φ + α by linarith)))
    (cuts.atMost.1 (P.mem_within h (le_refl (φ + α)))), turns⟩

/-- **Definition 3.5 (a)** holds with equality. -/
theorem shift_iff : P.semistable (φ + π) (E⟦(1 : ℤ)⟧) ↔ P.semistable φ E := P.turn_iff isSymmetry_shift P.shift_mem

end Slicing

end FourierGrowth
