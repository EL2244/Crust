import MappingClasses.Returns.Crossings
import MappingClasses.Arcs.Surgery

/-!
# The first crossing

Follow a simple arc `r` until it first meets a family of disjoint simple arcs, and go back to the puncture along the arc
that was met. By the surgery of `Arcs/Surgery`, the result is simple and misses the family. So the first crossing is a
closest return.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T : Triangulation} {p r s : Cusp} {u v : Perm Cusp}

/-- If the first chord of a system that `r` crosses is a lift of `s`, then it gives the first crossing with `s`. -/
theorem IsFirstCrossed.isFirst {E : Set Chord} {b c : Cusp} (first : IsFirstCrossed E p r b c)
    (lift : ∀ {v}, v ∈ T.deck → (v p, v s) ∈ E) (hu : u ∈ T.deck) (ends : u p = b ∧ u s = c ∨ u s = b ∧ u p = c) :
    T.IsFirst p r s u := by
  have cross : Linked p r b c := .inl ⟨first.right, first.left⟩
  have before {v} (hv : v ∈ T.meets p r s) : Shields p b c (v p) (v s) := by
    by_picture [first.right, first.left, hv.2, first.misses_right (lift hv.1), first.misses_left (lift hv.1)]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends
  · exact ⟨⟨hu, cross⟩, before⟩
  · exact ⟨⟨hu, cross.swap_right⟩, fun hv => (before hv).swap⟩

/-- The first crossing with a family cuts off a triangle, whose two new sides miss the family. -/
theorem exists_first_of_family {A : Set Cusp} (apart : ∀ s ∈ A, ∀ t ∈ A, T.Apart (p, s) (p, t)) (hs : s ∈ A)
    (hu : u ∈ T.meets p r s) : ∃ s ∈ A, ∃ u, T.IsFirst p r s u ∧
      (T.IsArc (p, r) → ∀ t ∈ A, p ≠ t → T.IsArcSystem {(p, u p), (p, u s), (p, t)}) := by
  let B : Set Chord := {a | a.1 = p ∧ a.2 ∈ A ∧ p ≠ a.2}
  have system : T.IsArcSystem B := ⟨fun a h => h.1 ▸ h.2.2, by
    rintro ⟨_, s⟩ ⟨rfl, hs, -⟩ ⟨_, t⟩ ⟨e, ht, -⟩
    obtain rfl : _ = _ := e
    exact apart s hs t ht⟩
  have lift {s v} (hs : (p, s) ∈ B) (hv : v ∈ T.deck) : (v p, v s) ∈ T.arcs B := ⟨_, hs, .inl (sameArc_smul hv _)⟩
  obtain ⟨b, c, first⟩ := system.lifted.exists_isFirstCrossed (x := p) (y := r) fun h =>
    h (lift ⟨rfl, hs, fun e => hu.2.ne_right (congrArg u e)⟩ hu.1) hu.2
  obtain ⟨s, hs, u, hu, ends⟩ : ∃ s, (p, s) ∈ B ∧ ∃ u ∈ T.deck, u p = b ∧ u s = c ∨ u s = b ∧ u p = c := by
    obtain ⟨⟨_, s⟩, ⟨rfl, hs⟩, ⟨u, hu, ends⟩ | ⟨u, hu, ends⟩⟩ := first.mem
    exacts [⟨s, ⟨rfl, hs⟩, u, hu, .inl ends⟩, ⟨s, ⟨rfl, hs⟩, u, hu, .inr ends⟩]
  refine ⟨s, hs.2.1, u, first.isFirst (lift hs) hu ends,
    fun hr t ht ne => (system.lifted.insert_unicorns hr first).mono ?_⟩
  have : (p, t) ∈ T.arcs B := subset_arcs ⟨rfl, ht, ne⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends <;> simp [Set.insert_subset_iff, this]

theorem exists_isFirst (hs : T.IsArc (p, s)) (hu : u ∈ T.meets p r s) : ∃ u, T.IsFirst p r s u := by
  obtain ⟨_, rfl, u, h, -⟩ := exists_first_of_family (A := {s}) (by simpa using hs.apart) rfl hu
  exact ⟨u, h⟩

namespace Triangulation.IsFirst

theorem unique (h : T.IsFirst p r s u) (h' : T.IsFirst p r s v) : u = v :=
  (h.before h'.mem).antisymm (h'.before h.mem) h.mem h'.mem.1

/-- The first crossing cuts off a triangle. -/
theorem isArcSystem (h : T.IsFirst p r s u) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) :
    T.IsArcSystem {(p, u p), (p, u s), (p, s)} := by
  obtain ⟨_, rfl, v, h', system⟩ := exists_first_of_family (A := {s}) (by simpa using hs.apart) rfl h.mem
  exact h'.unique h ▸ system hr _ rfl hs.ne

/-- **The first crossing is a closest return.** -/
theorem mem_returns (h : T.IsFirst p r s u) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) : u ∈ T.returns p r s :=
  ⟨h.mem, (h.isArcSystem hr hs).isArc (by simp)⟩

/-- One can also go back along the other part of `s`. -/
theorem isArc_far (h : T.IsFirst p r s u) (hr : T.IsArc (p, r)) (hs : T.IsArc (p, s)) : T.IsArc (p, u s) :=
  (h.isArcSystem hr hs).isArc (by simp)

end Triangulation.IsFirst

/-- If `r` crosses a family of disjoint arcs, then it makes a return to one of them that misses them all. -/
theorem exists_return_apart {A : Set Cusp} (apart : ∀ s ∈ A, ∀ t ∈ A, T.Apart (p, s) (p, t)) (hr : T.IsArc (p, r))
    (hs : s ∈ A) (hu : u ∈ T.meets p r s) : ∃ s ∈ A, ∃ u ∈ T.returns p r s, ∀ t ∈ A, T.Apart (p, u p) (p, t) := by
  obtain ⟨s, hs, u, first, system⟩ := exists_first_of_family apart hs hu
  refine ⟨s, hs, u, first.mem_returns hr ⟨fun e => first.mem.2.ne_right (congrArg u e), apart s hs s hs⟩,
    fun t ht => ?_⟩
  by_cases e : p = t
  · exact fun γ _ l => l.ne_right (congrArg γ e)
  · exact (system hr t ht e).apart _ (by simp) _ (by simp)

end MappingClasses
