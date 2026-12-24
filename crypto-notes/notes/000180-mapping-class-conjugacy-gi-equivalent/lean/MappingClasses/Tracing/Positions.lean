import MappingClasses.Cover.Deck

/-!
# The position of a strand on an edge

A *strand* is a lift of an oriented arc or curve. Arcs and curves are traced in the same way, so we describe a strand of
either kind by its *side function*, which tells on which side of it each cusp lies: `1` on the left, `-1` on the right,
and `0` at an end.

The strands of disjoint arcs or curves that cross an edge are then ordered pointwise, and can be numbered from the
beginning of the edge. In the next triangle the first few turn left and keep their numbers, the last few turn right, and
any others end at the opposite corner. The numbers of crossings with the three sides tell how many do which
(`corner_eq`). This is the usual theory of normal coordinates (Section 6.1).
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- `F` consists of the side functions of all lifts, in both directions, of some disjoint simple arcs or curves. -/
structure Triangulation.IsSideFamily (T : Triangulation) (F : Set (Cusp → ℤ)) : Prop where
  range : ∀ s ∈ F, ∀ x, s x = 1 ∨ s x = 0 ∨ s x = -1
  neg_mem : ∀ s ∈ F, -s ∈ F
  comp_mem : ∀ s ∈ F, ∀ γ ∈ T.deck, s ∘ γ ∈ F
  nested : ∀ s ∈ F, ∀ t ∈ F, s ≤ t ∨ t ≤ s ∨ -s ≤ t ∨ t ≤ -s
  finite : ∀ x y, {s ∈ F | s x = 1 ∧ s y = -1}.Finite

namespace Strand

variable (F : Set (Cusp → ℤ)) (s : Cusp → ℤ) (x y z : Cusp)

/-- The strands that have `x` on their left and `y` on their right. -/
def across : Set (Cusp → ℤ) := {s ∈ F | s x = 1 ∧ s y = -1}

/-- The number of strands that cross the chord from `x` to `y` before `s` does. -/
def position : ℕ := {t ∈ across F x y | t < s}.ncard

/-- The number of strands that cut off the corner `x` of a triangle. -/
def corner : ℕ := {t ∈ across F x y | t z = -1}.ncard

end Strand

namespace Triangulation.IsSideFamily

open Strand

variable {T : Triangulation} {F : Set (Cusp → ℤ)} {s t : Cusp → ℤ} {x y z : Cusp} {γ : Perm Cusp} (h : T.IsSideFamily F)
include h

theorem finite_sep (x y : Cusp) (p : (Cusp → ℤ) → Prop) : {t ∈ across F x y | p t}.Finite :=
  (h.finite x y).sep p

theorem neg_mem_across : -s ∈ across F y x ↔ s ∈ across F x y :=
  ⟨fun ⟨mem, hy, hx⟩ => ⟨by simpa using h.neg_mem _ mem, by simpa using hx, by simp at hy; omega⟩,
    fun ⟨mem, hx, hy⟩ => ⟨h.neg_mem _ mem, by simp [hy], by simp [hx]⟩⟩

theorem comp_mem_across (hγ : γ ∈ T.deck) : s ∘ γ ∈ across F x y ↔ s ∈ across F (γ x) (γ y) :=
  and_congr_left' ⟨fun mem => by simpa [Function.comp_def] using h.comp_mem _ mem _ (inv_mem hγ), (h.comp_mem _ · _ hγ)⟩

/-- The strands that cross a chord are linearly ordered. -/
theorem le_total (hs : s ∈ across F x y) (ht : t ∈ across F x y) : s ≤ t ∨ t ≤ s := by
  obtain le | le | le | le := h.nested s hs.1 t ht.1
  exacts [.inl le, .inr le, by simpa [hs.2.2, ht.2.2] using le y, by simpa [hs.2.1, ht.2.1] using le x]

theorem lt_of_apply_lt (hs : s ∈ across F x y) (ht : t ∈ across F x y) (lt : s z < t z) : s < t :=
  lt_of_le_not_ge ((h.le_total hs ht).resolve_right fun le => (le z).not_gt lt) fun le => (le z).not_gt lt

theorem ncard_across_comm (x y : Cusp) : (across F x y).ncard = (across F y x).ncard :=
  Set.BijOn.ncard_eq <| (Equiv.neg _).bijOn fun _ => h.neg_mem_across

theorem ncard_across_apply (hγ : γ ∈ T.deck) : (across F (γ x) (γ y)).ncard = (across F x y).ncard :=
  Set.BijOn.ncard_eq <| (γ.symm.arrowCongr (.refl ℤ)).bijOn fun _ => h.comp_mem_across hγ

theorem position_apply (hγ : γ ∈ T.deck) : position F s (γ x) (γ y) = position F (s ∘ γ) x y := by
  have le (s t : Cusp → ℤ) : s ∘ γ ≤ t ∘ γ ↔ s ≤ t := γ.forall_congr_right (q := fun x => s x ≤ t x)
  exact Set.BijOn.ncard_eq <| (γ.symm.arrowCongr (.refl ℤ)).bijOn fun t =>
    and_congr (h.comp_mem_across hγ) (lt_iff_lt_of_le_iff_le' (le s t) (le t s))

/-- Counting from the other end of the edge. -/
theorem position_add_position_neg (hs : s ∈ across F x y) :
    position F s x y + position F (-s) y x + 1 = (across F x y).ncard := by
  have after : {t ∈ across F x y | s < t}.ncard = position F (-s) y x :=
    Set.BijOn.ncard_eq <| (Equiv.neg _).bijOn fun t => and_congr h.neg_mem_across (neg_lt_neg_iff (a := t))
  rw [← after, position, ← Set.ncard_union_eq (Set.disjoint_left.2 fun _ a b => by exact lt_asymm a.2 b.2)
    (h.finite_sep ..) (h.finite_sep ..),
    ← Set.ncard_insert_of_notMem (a := s) (by simp) ((h.finite_sep ..).union (h.finite_sep ..))]
  refine congrArg _ (Set.ext fun t => ⟨by rintro (rfl | ⟨ht, -⟩ | ⟨ht, -⟩) <;> assumption, fun ht => ?_⟩)
  obtain same | ne := eq_or_ne t s
  exacts [.inl same, .inr ((h.le_total ht hs).imp (⟨ht, ·.lt_of_ne ne⟩) (⟨ht, ·.lt_of_ne' ne⟩))]

theorem position_lt_position (hs : s ∈ across F x y) (lt : s < t) : position F s x y < position F t x y :=
  Set.ncard_lt_ncard ⟨fun _ hr => ⟨hr.1, hr.2.trans lt⟩, fun sub => lt_irrefl s (sub ⟨hs, lt⟩).2⟩ (h.finite_sep ..)

theorem position_injOn (x y : Cusp) : Set.InjOn (position F · x y) (across F x y) := fun _ hs _ ht eq =>
  by_contra fun ne => (h.le_total hs ht).elim (fun le => (h.position_lt_position hs (le.lt_of_ne ne)).ne eq)
    fun le => (h.position_lt_position ht (le.lt_of_ne' ne)).ne' eq

/-- Every position is taken by a strand. -/
theorem exists_position_eq {k : ℕ} (lt : k < (across F x y).ncard) : ∃ s ∈ across F x y, position F s x y = k := by
  have all : (position F · x y) '' across F x y = Set.Iio (across F x y).ncard :=
    Set.eq_of_subset_of_ncard_le (by rintro _ ⟨s, hs, rfl⟩; have := h.position_add_position_neg hs; simp; omega)
      (by rw [Set.ncard_Iio_nat, (h.position_injOn x y).ncard_image])
  exact all.superset lt

/-- The strands that turn left come first. -/
theorem position_lt_corner_iff (hs : s ∈ across F x y) : position F s x y < corner F x y z ↔ s z = -1 := by
  refine ⟨fun lt => by_contra fun ne => lt.not_ge ?_, fun turns => ?_⟩
  · refine Set.ncard_le_ncard (fun t ⟨ht, turns⟩ => ⟨ht, h.lt_of_apply_lt (z := z) ht hs ?_⟩) (h.finite_sep ..)
    have := h.range s hs.1 z
    omega
  · refine Set.ncard_lt_ncard ⟨fun t ⟨ht, lt⟩ => ⟨ht, ?_⟩, fun sub => lt_irrefl s (sub ⟨hs, turns⟩).2⟩ (h.finite_sep ..)
    have := h.range t ht.1 z
    have : t z ≤ s z := lt.le z
    omega

/-- They keep their numbers. -/
theorem position_turn (hs : s ∈ across F x y) (turns : s z = -1) : position F s x z = position F s x y := by
  have sub {y z : Cusp} (hz : s z = -1) : {t ∈ across F x y | t < s} ⊆ {t ∈ across F x z | t < s} := fun t ⟨ht, lt⟩ =>
    ⟨⟨ht.1, ht.2.1, by have := h.range t ht.1 z; have : t z ≤ s z := lt.le z; omega⟩, lt⟩
  exact congrArg Set.ncard ((sub hs.2.2).antisymm (sub turns))

/-- A strand that enters a triangle cuts off one of two corners, or ends at the third. -/
theorem ncard_across_eq (x y z : Cusp) :
    (across F x y).ncard = corner F x y z + corner F y z x + {t ∈ across F x y | t z = 0}.ncard := by
  have right : {t ∈ across F x y | t z = 1}.ncard = corner F y z x :=
    Set.BijOn.ncard_eq <| (Equiv.neg _).bijOn fun t => by
      simp only [Equiv.neg_apply, Set.mem_ofPred_eq, h.neg_mem_across]
      simp only [across, Set.mem_ofPred_eq, Pi.neg_apply, neg_inj]
      tauto
  rw [← right, corner, ← Set.ncard_union_eq (Set.disjoint_left.2 (by grind)) (h.finite_sep ..) (h.finite_sep ..),
    ← Set.ncard_union_eq (Set.disjoint_left.2 (by grind)) ((h.finite_sep ..).union (h.finite_sep ..)) (h.finite_sep ..)]
  exact congrArg _ (Set.ext fun t => by have := fun ht : t ∈ across F x y => h.range t ht.1 z; grind)

/-- If a strand ends at a corner, then none cuts off that corner, and none ends at the next one. -/
theorem ending_excludes (x y z : Cusp) : {t ∈ across F x y | t z = 0}.ncard = 0 ∨
    corner F z x y = 0 ∧ {t ∈ across F y z | t x = 0}.ncard = 0 := by
  simp only [corner, Set.ncard_eq_zero (h.finite_sep ..), Set.eq_empty_iff_forall_notMem]
  refine or_iff_not_imp_left.2 fun some => ?_
  obtain ⟨s, ⟨mem, hx, hy⟩, hz⟩ := not_forall_not.1 some
  constructor <;> rintro t ⟨⟨mem', _, _⟩, _⟩ <;> obtain le | le | le | le := h.nested s mem t mem' <;>
    (have := And.intro (le x) (And.intro (le y) (le z)); simp only [Pi.neg_apply, hx] at this; omega)

/-- The normal coordinates determine the number of strands at each corner. -/
theorem corner_eq (x y z : Cusp) : corner F x y z = min (min (across F x y).ncard (across F z x).ncard)
    (((across F x y).ncard + (across F z x).ncard - (across F y z).ncard) / 2) := by
  have := h.ncard_across_eq x y z
  have := h.ncard_across_eq y z x
  have := h.ncard_across_eq z x y
  have := h.ending_excludes x y z
  have := h.ending_excludes y z x
  have := h.ending_excludes z x y
  omega

end Triangulation.IsSideFamily

end MappingClasses
