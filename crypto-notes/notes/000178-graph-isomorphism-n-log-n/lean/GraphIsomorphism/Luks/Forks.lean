import GraphIsomorphism.Luks.Frames

/-!
# From the forks to the frame (Lemma 11.5)

The list `T` of the forks gives the graph and its distances. Along an arc that replaces `a` with `b`, one moves away
from exactly the points that have `a` and not `b`. The union over all `b` is the star of `a`.
-/

noncomputable section

namespace GraphIsomorphism.Forks

open Finset Johnson

variable {Y : Type} [DecidableEq Y] (B : Finset Y) (T : Finset (Y × Y × Y)) (far : ℕ)

/-- A set of points together with their neighbors. -/
def grow (U : Finset Y) : Finset Y := {ω ∈ B | ω ∈ U ∨ ∃ t ∈ T, t.1 = ω ∧ t.2.1 ∈ U}

/-- The points within `n` moves of `η`. -/
def ball (η : Y) (n : ℕ) : Finset Y := (grow B T)^[n] {ω ∈ B | ω = η}

/-- `η` is closer to `ω` than to `ν`. No distance is as large as `far`. -/
def Closer (ω ν η : Y) : Prop := ∃ n < far, ω ∈ ball B T η n ∧ ν ∉ ball B T η n

open Classical in
/-- The star of the element that the arc from `ω` to `ν` removes. -/
def star (ω ν : Y) : Finset Y :=
  {η ∈ B | Closer B T far ω ν η ∨ ∃ t ∈ T, t.1 = ω ∧ t.2.1 = ν ∧ Closer B T far ω t.2.2 η}

/-- A star, and the stars of the elements by which its own can be replaced. -/
def stars (X : Finset Y) : Finset (Finset Y) :=
  insert X (({t ∈ T | star B T far t.1 t.2.1 = X} : Finset _).image fun t => star B T far t.2.1 t.1)

/-- The frame that is read off from `T`. -/
def frame : Finset (Finset (Finset Y)) := T.image fun t => stars B T far (star B T far t.1 t.2.1)

variable {B T far} {A : Type} [Group A] [MulAction A Y] {H : Subgroup A} {k j r : ℕ} {N : Naming H B k j r}
  (hT : ∀ t, t ∈ T ↔ N.IsFork t) {ω ν η : Y} {i : Fin r} {a b : Fin k}

include hT

omit [DecidableEq Y] in
theorem exists_fork (h : N.Arc ω ν i a b) : ∃ ν', (ω, ν, ν') ∈ T :=
  let ⟨c, ν', ne, h'⟩ := h.exists_other
  ⟨ν', (hT _).2 ⟨i, a, b, c, ne, h, h'⟩⟩

/-- The distance in the graph is the number of elements that have to be replaced. -/
theorem mem_ball (hη : η ∈ B) (n : ℕ) (hω : ω ∈ B) : ω ∈ ball B T η n ↔ distance (N.name ω) (N.name η) ≤ n := by
  have same {ω} (hω : ω ∈ B) (l) : #(N.name ω l) = #(N.name η l) := (N.card ω hω l).trans (N.card η hη l).symm
  induction n generalizing ω with
  | zero =>
    rw [Nat.le_zero, distance_eq_zero (same hω)]
    exact mem_filter.trans ⟨fun h => congrArg _ h.2, fun h => ⟨hω, N.inj ω hω η hη h⟩⟩
  | succ n ih =>
    have step : ball B T η (n + 1) = grow B T (ball B T η n) := Function.iterate_succ_apply' ..
    rw [step]
    refine mem_filter.trans ((and_congr_right' (or_congr_left (ih hω))).trans ?_)
    constructor
    · rintro ⟨-, h | ⟨t, ht, rfl, near⟩⟩
      · omega
      obtain ⟨i, a, b, _, -, h, -⟩ := (hT t).1 ht
      have := (ih h.2.1).1 near
      have := h.2.2.distance_eq (N.name η)
      split_ifs at this <;> omega
    · refine fun le => ⟨hω, or_iff_not_imp_left.2 fun no => ?_⟩
      obtain ⟨i, a, b, old, new, ha, hb⟩ := exists_exchange (same hω) (mt (distance_eq_zero (same hω)).2 (by omega))
      obtain ⟨ν, h⟩ := N.exists_arc_from hω old new
      obtain ⟨ν', mem⟩ := exists_fork hT h
      have := h.2.2.distance_eq (N.name η)
      rw [ite_eq_right ha, ite_eq_left hb] at this
      exact ⟨_, mem, rfl, (ih h.2.1).2 (by omega)⟩

variable (lt : r * k < far)

include lt

/-- Replacing `a` with `b` leads away from the points that have `a` and not `b`. -/
theorem closer_iff (h : N.Arc ω ν i a b) (hη : η ∈ B) : Closer B T far ω ν η ↔ a ∈ N.name η i ∧ b ∉ N.name η i := by
  have eq := h.2.2.distance_eq (N.name η)
  simp only [Closer, mem_ball hT hη _ h.1, mem_ball hT hη _ h.2.1]
  constructor
  · rintro ⟨n, -, le, no⟩
    split_ifs at eq <;> first | omega | exact ⟨‹_›, ‹_›⟩
  · rintro ⟨ha, hb⟩
    rw [ite_eq_left ha, ite_eq_right hb] at eq
    exact ⟨_, distance_le.trans_lt lt, le_rfl, by omega⟩

theorem star_eq (h : N.Arc ω ν i a b) : star B T far ω ν = N.star i a := by
  classical
  unfold star Naming.star
  ext η
  simp only [mem_filter]
  refine and_congr_right fun hη => ⟨?_, fun ha => ?_⟩
  · rintro (near | ⟨t, ht, rfl, rfl, near⟩)
    · exact ((closer_iff hT lt h hη).1 near).1
    obtain ⟨i', a', _, _, -, h₁, h₂⟩ := (hT t).1 ht
    obtain ⟨rfl, rfl⟩ := h.2.2.label_eq h₁.2.2
    exact ((closer_iff hT lt h₂ hη).1 near).1
  -- Two subsets with a common element cannot cover everything.
  obtain ⟨c, hc, -⟩ := exists_outside (S := N.name ω i ∪ N.name η i) [] (by
    have := card_union_add_card_inter (N.name ω i) (N.name η i)
    have := card_pos.2 ⟨a, mem_inter.2 ⟨h.2.2.old, ha⟩⟩
    have := N.card ω h.1 i
    have := N.card η hη i
    have := N.bounds
    rw [List.length_nil]
    omega)
  rw [mem_union, not_or] at hc
  obtain rfl | ne := eq_or_ne b c
  · exact .inl ((closer_iff hT lt h hη).2 ⟨ha, hc.2⟩)
  obtain ⟨ν', h'⟩ := N.exists_arc_from h.1 h.2.2.old hc.1
  exact .inr ⟨(ω, ν, ν'), (hT _).2 ⟨i, a, b, c, ne, h, h'⟩, rfl, rfl, (closer_iff hT lt h' hη).2 ⟨ha, hc.2⟩⟩

theorem stars_eq : stars B T far (N.star i a) = N.stars i := by
  refine Subset.antisymm (insert_subset (mem_image_of_mem _ (mem_univ _)) (image_subset_iff.2 fun t ht => ?_))
    fun X hX => ?_
  · obtain ⟨ht, eq⟩ := mem_filter.1 ht
    obtain ⟨i', a', b, _, -, h, -⟩ := (hT t).1 ht
    rw [star_eq hT lt h, N.star_inj] at eq
    rw [star_eq hT lt h.symm, eq.1]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨b, -, rfl⟩ := mem_image.1 hX
  obtain rfl | ne := eq_or_ne a b
  · exact mem_insert_self ..
  obtain ⟨ω, ν, h⟩ := N.exists_arc i ne
  obtain ⟨ν', mem⟩ := exists_fork hT h
  exact mem_insert_of_mem (mem_image.2 ⟨_, mem_filter.2 ⟨mem, star_eq hT lt h⟩, star_eq hT lt h.symm⟩)

/-- The forks determine the frame. -/
theorem frame_eq : frame B T far = N.frame := by
  refine Subset.antisymm (image_subset_iff.2 fun t ht => ?_) (image_subset_iff.2 fun i _ => ?_)
  · obtain ⟨i, a, b, _, -, h, -⟩ := (hT t).1 ht
    rw [star_eq hT lt h, stars_eq hT lt]
    exact mem_image_of_mem _ (mem_univ _)
  · obtain ⟨b, ω, ν, h⟩ := N.exists_arc_removing i ⟨0, by have := N.bounds; omega⟩
    obtain ⟨ν', mem⟩ := exists_fork hT h
    exact mem_image.2 ⟨_, mem, by rw [star_eq hT lt h, stars_eq hT lt]⟩

end GraphIsomorphism.Forks
