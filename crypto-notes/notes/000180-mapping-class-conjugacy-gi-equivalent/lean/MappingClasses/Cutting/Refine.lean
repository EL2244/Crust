import MappingClasses.Cutting.Restrict
import MappingClasses.Growth.Main
import MappingClasses.Periodic.Algorithm
import MappingClasses.Pieces.Canonical
import MappingClasses.Tracing.Curves

/-!
# Cutting once more

Given an invariant curve system, we compute the first-return map of each piece. If one of them is neither periodic nor
pseudo-Anosov, then `Growth` finds curves that reduce it, and we add their orbits to the system. This is one round of
the loop in Section 16.3 of note 000179 on braids.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

section
variable (T : Triangulation) (L : List Lift) (f : Lift) (i : ℕ)

/-- The period of the `i`-th piece. -/
def period : ℕ := firstTime T.size fun n => (canFind_restriction.run (T, L, T.power f n, i)).1 = i

/-- The first-return map of the `i`-th piece, with a short code. -/
def firstReturn : Lift :=
  tidyClass (T.piece L i) (T.piece L i) (canFind_restriction.run (T, L, T.power f (period T L f i), i)).2

/-- Curves of the `i`-th piece that reduce its first-return map. -/
def reducing : List Lift :=
  if canFind_isPeriodic.run (T.piece L i, firstReturn T L f i) then []
  else canFind_reducing.run (T.piece L i, firstReturn T L f i)

/-- Their orbits in the surface. -/
def newCurves : List Lift :=
  (List.range (period T L f i)).flatMap fun k => (reducing T L f i).map fun β =>
    T.power f k * T.inclusion L i β * (T.power f k)⁻¹

/-- The first piece that can be cut further. -/
def firstReducible : Option ℕ := (List.range (T.pieceCount L)).find? fun i => reducing T L f i ≠ []

/-- One round of cutting. -/
def refine : List Lift := T.tidyCurves (L ++ newCurves T L f ((firstReducible T L f).getD 0))

end

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation} {L : A → List Lift} {f : A → Lift} {i : A → ℕ}
  (hT : PTime e T) (hL : PTime e L) (hf : PTime e f)
include hT hL hf

@[ptime] theorem ptime_period (hi : PTime e i) : PTime e fun a => period (T a) (L a) (f a) (i a) := by polytime

@[ptime] theorem ptime_reducing (hi : PTime e i) : PTime e fun a => reducing (T a) (L a) (f a) (i a) := by polytime

@[ptime] theorem ptime_refine : PTime e fun a => refine (T a) (L a) (f a) := by polytime

end

variable {T : Triangulation} {L : List Lift} {f : Lift} {i : ℕ} (h : T.IsCurveSystem (T.curves L)) (hf : IsLift T T f.1)
  (invariant : Preserves f.1 (T.curves L))
include h hf invariant

theorem restricts_power (i : Fin h.cut.count) (n : ℕ) : ∃ j : Fin h.cut.count,
    (canFind_restriction.run (T, L, T.power f n, i.val)).1 = j ∧
      h.cut.Restricts h.cut (f.1 ^ n) i j (canFind_restriction.run (T, L, T.power f n, i.val)).2.1 := by
  have power : (T.power f n).1 = f.1 ^ n := by simp [hf.power_eq]
  obtain ⟨lt, δ, hδ, induces⟩ :=
    canFind_restriction.spec (T, L, T.power f n, i.val) ⟨h, power ▸ hf.pow n, power ▸ invariant.pow n⟩
  rw [power] at induces
  exact ⟨⟨_, lt⟩, rfl, (h.isPiece _).isLift (h.isPiece _) ((hf.pow n).deck_mul hδ) induces, δ, hδ, induces⟩

/-- The search finds the period, because there are at most `T.size` pieces. -/
theorem isLeast_period (lt : i < T.pieceCount L) :
    IsLeast {n | 0 < n ∧ ∃ δ ∈ T.deck, ∃ g, Induces (T.collapse L i) (T.collapse L i) (δ * f.1 ^ n) g}
      (period T L f i) := by
  choose image eq restricts using restricts_power h hf invariant ⟨i, lt⟩
  refine isLeast_firstTime (P := fun n => ∃ δ ∈ T.deck, ∃ g, Induces (T.collapse L i) (T.collapse L i) (δ * f.1 ^ n) g)
    (fun n => decide_eq_true_iff.trans ⟨fun back => ?_, fun back => ?_⟩) ?_
  · obtain ⟨-, δ, hδ, induces : Induces _ (T.collapse L (image n)) _ _⟩ := restricts n
    rw [← eq n, back] at induces
    exact ⟨δ, hδ, _, induces⟩
  · obtain ⟨δ, hδ, g, induces⟩ := back
    exact (eq n).trans (congrArg Fin.val ((restricts n).unique (j' := ⟨i, lt⟩)
      ⟨(h.isPiece _).isLift (h.isPiece _) ((hf.pow n).deck_mul hδ) induces, δ, hδ, induces⟩).1)
  obtain ⟨a, b, early, same⟩ : ∃ a b : Fin (T.size + 1), a < b ∧ image a = image b := by
    obtain ⟨a, b, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a : Fin (T.size + 1) => image a)
      (by simpa using Nat.lt_succ_of_le h.cut.count_le)
    exact (lt_or_gt_of_ne ne).elim (⟨a, b, ·, same⟩) (⟨b, a, ·, same.symm⟩)
  obtain ⟨-, δ, hδ, induces⟩ := ((restricts a).inv (hf.pow a)).mul (hf.pow a).inv (same ▸ restricts b)
  rw [show (f.1 ^ a.val)⁻¹ * f.1 ^ b.val = f.1 ^ (b.val - a) by
    rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt early)]] at induces
  exact ⟨b - a, by omega, by omega, δ, hδ, _, induces⟩

theorem restricts_firstReturn (lt : i < T.pieceCount L) :
    h.cut.Restricts h.cut (f.1 ^ period T L f i) ⟨i, lt⟩ ⟨i, lt⟩ (firstReturn T L f i).1 := by
  obtain ⟨j, -, restricts⟩ := restricts_power h hf invariant ⟨i, lt⟩ (period T L f i)
  obtain ⟨-, δ, hδ, g, induces⟩ := (isLeast_period h hf invariant lt).1
  obtain rfl := (restricts.unique (j' := ⟨i, lt⟩)
    ⟨(h.isPiece _).isLift (h.isPiece _) ((hf.pow _).deck_mul hδ) induces, δ, hδ, induces⟩).1
  obtain ⟨γ, hγ, tidy⟩ := restricts.1.tidyClass_eq
  exact restricts.congr_right (mul_inv_eq_of_eq_mul tidy ▸ hγ)

theorem isReturnMap_firstReturn (lt : i < T.pieceCount L) :
    T.IsReturnMap f.1 (T.collapse L i) (firstReturn T L f i).1 :=
  ⟨_, Nat.succ_pos _, (restricts_firstReturn h hf invariant lt).2⟩

/-- The curves that we find in a piece are an invariant system. It is empty exactly if the piece is periodic or
pseudo-Anosov. -/
theorem reducing_spec (lt : i < T.pieceCount L) :
    let Y := T.piece L i
    let g := (firstReturn T L f i).1
    Y.IsCurveSystem (Y.curves (reducing T L f i)) ∧ Preserves g (Y.curves (reducing T L f i)) ∧
      (reducing T L f i = [] ↔ Y.IsPeriodic g ∨ Y.IsPseudoAnosov g) := by
  have hg : IsLift (T.piece L i) (T.piece L i) _ := (restricts_firstReturn h hf invariant lt).1
  have test : _ ↔ _ := canFind_isPeriodic.spec (T.piece L i, firstReturn T L f i) hg
  dsimp only [reducing]
  split
  next periodic =>
    rw [curves_nil]
    exact ⟨isCurveSystem_empty, fun _ => Iff.rfl, iff_of_true rfl (.inl (test.1 periodic))⟩
  next infinite =>
    obtain ⟨system, preserves, last⟩ :=
      canFind_reducing.spec (T.piece L i, firstReturn T L f i) ⟨hg, mt test.2 infinite⟩
    exact ⟨system, preserves, fun nil => .inr (last nil), fun type => List.eq_nil_iff_forall_not_mem.2 fun β mem =>
      (type.resolve_left (mt test.2 infinite)).2 _ (system.hasFiniteOrbit hg preserves (mem_curves mem))⟩

/-- Nothing is left to cut exactly if the system contains the canonical one. -/
theorem firstReducible_eq_none : firstReducible T L f = none ↔ T.crs f.1 ⊆ T.curves L := by
  rw [← isReduction_iff hf h invariant]
  simp only [firstReducible, List.find?_eq_none, List.mem_range, decide_eq_true_eq, Ne, not_not]
  exact ⟨fun none => h.cut.isReduction hf invariant fun i =>
      ⟨_, isReturnMap_firstReturn h hf invariant i.2, (reducing_spec h hf invariant i.2).2.2.1 (none i i.2)⟩,
    fun reduction i lt => (reducing_spec h hf invariant lt).2.2.2
      (reduction.types _ _ _ (h.isPiece i) (isReturnMap_firstReturn h hf invariant lt))⟩

theorem curves_newCurves (lt : i < T.pieceCount L) : T.curves (newCurves T L f i) =
    {γ | ∃ β ∈ (T.piece L i).curves (reducing T L f i), ∃ k < period T L f i,
      T.SameCurve (f.1 ^ k * T.embed (T.collapse L i) β * (f.1 ^ k)⁻¹) γ} := by
  have piece := h.isPiece i
  have deck {β} (mem : β ∈ reducing T L f i) := ((reducing_spec h hf invariant lt).1.isCurve _ (mem_curves mem)).mem
  have value {β} (mem : β ∈ reducing T L f i) (k : ℕ) :
      (T.power f k * T.inclusion L i β * (T.power f k)⁻¹).1 = f.1 ^ k * T.embed (T.collapse L i) β.1 * (f.1 ^ k)⁻¹ ∧
      (T.power f k * T.inclusion L i β * (T.power f k)⁻¹).1⁻¹ =
        f.1 ^ k * T.embed (T.collapse L i) β.1⁻¹ * (f.1 ^ k)⁻¹ := by
    simp [hf.power_eq, h.inclusion_eq (deck mem), piece.embed_inv (deck mem), mul_assoc]
  have lift {β β'} (hβ : β ∈ (T.piece L i).deck) :
      (T.piece L i).SameCurve β β' → T.SameCurve (T.embed (T.collapse L i) β) (T.embed (T.collapse L i) β') :=
    fun ⟨δ, hδ, eq⟩ => ⟨_, piece.embed_mem hδ,
      eq ▸ (piece.embed_conj piece (.of_mem (piece.embed_mem hδ)) (piece.induces_embed hδ) hβ).symm⟩
  ext γ
  constructor
  · rintro ⟨_, new, same⟩
    obtain ⟨k, early, new⟩ := List.mem_flatMap.1 new
    obtain ⟨β, mem, rfl⟩ := List.mem_map.1 new
    rw [(value mem k).2, (value mem k).1] at same
    exact same.elim (⟨_, mem_curves mem, k, List.mem_range.1 early, ·⟩)
      (⟨_, ⟨β, mem, .inr (.refl _)⟩, k, List.mem_range.1 early, ·⟩)
  · rintro ⟨β', ⟨β, mem, parallel⟩, k, early, same⟩
    refine ⟨_, List.mem_flatMap.2 ⟨k, List.mem_range.2 early, List.mem_map_of_mem mem⟩, ?_⟩
    rw [(value mem k).2, (value mem k).1]
    exact parallel.imp (fun s => ((lift (deck mem) s).conj (hf.pow k)).trans same)
      fun s => ((lift (inv_mem (deck mem)) s).conj (hf.pow k)).trans same

/-- With the new curves, we still have an invariant curve system. -/
theorem isCurveSystem_append_newCurves (lt : i < T.pieceCount L) :
    T.IsCurveSystem (T.curves (L ++ newCurves T L f i)) ∧ Preserves f.1 (T.curves (L ++ newCurves T L f i)) :=
  let ⟨system, preserves, _⟩ := reducing_spec h hf invariant lt
  (h.isPiece i).isCurveSystem_extend hf invariant (isLeast_period h hf invariant lt)
    (restricts_firstReturn h hf invariant lt).2 system preserves
    (by rw [curves_append, curves_newCurves h hf invariant lt])

omit hf invariant in
theorem getD_firstReducible_lt : (firstReducible T L f).getD 0 < T.pieceCount L := by
  cases found : firstReducible T L f
  exacts [h.cut.count_pos, List.mem_range.1 (List.mem_of_find?_eq_some found)]

theorem curves_refine : T.curves (refine T L f) = T.curves (L ++ newCurves T L f ((firstReducible T L f).getD 0)) :=
  (isCurveSystem_append_newCurves h hf invariant (getD_firstReducible_lt h)).1.curves_tidyCurves

/-- A round adds a curve, unless the system contains the canonical one already. -/
theorem crs_subset_of_refine_subset (same : T.curves (refine T L f) ⊆ T.curves L) : T.crs f.1 ⊆ T.curves L := by
  refine (firstReducible_eq_none h hf invariant).1 (Option.eq_none_iff_forall_ne_some.2 fun i found => ?_)
  have lt := List.mem_range.1 (List.mem_of_find?_eq_some found)
  obtain ⟨β, mem⟩ := List.exists_mem_of_ne_nil (reducing T L f i) (by simpa using List.find?_some found)
  have curve := (reducing_spec h hf invariant lt).1.isCurve _ (mem_curves mem)
  rw [curves_refine h hf invariant, found, Option.getD_some, curves_append, curves_newCurves h hf invariant lt] at same
  have piece := h.isPiece i
  exact ((piece.isCurve_iff (piece.embed_mem curve.mem) (piece.induces_embed curve.mem)).1 curve).2
    (same (.inr ⟨_, mem_curves mem, 0, Nat.succ_pos _, by simpa using .refl _⟩))

end MappingClasses.Cutting
