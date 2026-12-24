import MappingClasses.Arcs.Crossings
import MappingClasses.Cover.Deck

/-!
# The lifts of a simple arc that cross a chord

These lifts are disjoint, so the chord meets them one after another. We describe this order by the cyclic order of the
ends alone (`Shields`). Then we number each lift by counting the lifts between it and one end of the chord (`layers`).
The count does not depend on the other end, and that is why parallel strands keep their distance.
-/

noncomputable section

namespace MappingClasses

open Equiv

section
variable {α : Type*} [LinearOrder α] {a b c d f g q x y y' : α}

/-- Seen from `x`, the chord from `c` to `d` lies behind the chord from `a` to `b`. They may have ends in common. -/
def Shields (x a b c d : α) : Prop := (c = a ∨ c = b ∨ Linked x c a b) ∧ (d = a ∨ d = b ∨ Linked x d a b)

theorem Shields.refl : Shields x a b a b := ⟨.inl rfl, .inr (.inl rfl)⟩

theorem Shields.swap (h : Shields x a b c d) : Shields x b a c d := by
  simpa only [Shields, or_left_comm, linked_swap_right (c := b)] using h

theorem PreservesOrder.shields_iff {φ : Perm α} (h : PreservesOrder φ) :
    Shields (φ x) (φ a) (φ b) (φ c) (φ d) ↔ Shields x a b c d := by
  simp only [Shields, h.linked_iff, φ.injective.eq_iff]

/-- A chord that crosses the farther of the two crosses the nearer one too. -/
theorem Shields.linked (h : Shields x a b c d) (l : Linked x y c d) : Linked x y a b := by by_picture [l, h]

theorem Shields.trans (h : Shields x a b c d) (h' : Shields x c d f g) : Shields x a b f g := by
  have behind {z : α} : z = c ∨ z = d ∨ Linked x z c d → z = a ∨ z = b ∨ Linked x z a b := by
    rintro (rfl | rfl | l)
    exacts [h.1, h.2, .inr (.inr (h.linked l))]
  exact h'.imp behind behind

/-- Of two disjoint chords that cross a third, one lies behind the other. -/
theorem shields_total (l : Linked x y a b) (l' : Linked x y c d) (h : ¬ Linked a b c d) :
    Shields x a b c d ∨ Shields x c d a b := by
  by_picture [l, l', h]

/-- From the other end of the chord, the order is the opposite one. -/
theorem Shields.reverse (h : Shields x a b c d) (l : Linked x y c d) : Shields y c d a b := by by_picture [l, h]

theorem Shields.ends_eq (h : Shields x a b c d) (h' : Shields x c d a b) (ne : c ≠ d) :
    c = a ∧ d = b ∨ c = b ∧ d = a := by
  by_picture [h, h', ne]

/-- The view is the same from every point on the same side of the nearer chord. -/
theorem Shields.move (h : Shields x a b c d) (l : Linked x q a b) (l' : Linked y q a b) : Shields y a b c d :=
  have behind {z : α} (k : Linked x z a b) : Linked y z a b := by by_picture [l, l', k]
  h.imp (.imp_right (.imp_right behind)) (.imp_right (.imp_right behind))

/-- A chord that crosses two chords crosses every chord between them. -/
theorem Shields.linked_middle (h : Shields x a b c d) (h' : Shields x c d f g) (l : Linked x q f g)
    (near : Linked y y' a b) (far : Linked y y' f g) : Linked y y' c d := by
  have middle := h'.linked l
  have first := h.linked middle
  have key {y y' : α} (side : Linked y q a b) (far : Linked y y' f g) : Linked y y' c d :=
    (h'.move middle ((h.reverse middle).linked side.swap_left).swap_left).linked far
  obtain side | side : Linked y q a b ∨ Linked y' q a b := by by_picture [first, near]
  exacts [key side far, (key side far.swap_left).swap_left]

end

namespace Triangulation

/-- The number of lifts of the arc from `a` to `b` that one crosses on the way from `x` to the far side of this lift. -/
def layers (T : Triangulation) (x a b : Cusp) : ℕ := {δ | δ ∈ T.deck ∧ Shields x (δ a) (δ b) a b}.ncard

variable {T : Triangulation} {a b x y z : Cusp} {γ δ : Perm Cusp}

theorem eq_of_shields (hγ : γ ∈ T.deck) (hδ : δ ∈ T.deck) (ne : a ≠ b) (h : Shields x (γ a) (γ b) (δ a) (δ b))
    (h' : Shields x (δ a) (δ b) (γ a) (γ b)) : γ = δ := by
  obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := h'.ends_eq h (γ.injective.ne ne)
  · exact deck_ext hγ hδ ne ha hb
  · exact absurd (eq_of_deck_swap (mul_mem (inv_mem hδ) hγ) (by simp [ha]) (by simp [hb])) ne

theorem layers_image (hγ : γ ∈ T.deck) :
    T.layers x (γ a) (γ b) = {δ | δ ∈ T.deck ∧ Shields x (δ a) (δ b) (γ a) (γ b)}.ncard :=
  Set.ncard_congr' <| (Equiv.mulRight γ).subtypeEquiv fun _ => and_congr_left' (mul_mem_cancel_right hγ).symm

theorem layers_apply (hγ : γ ∈ T.deck) : T.layers (γ x) (γ a) (γ b) = T.layers x a b := by
  rw [layers_image hγ, eq_comm]
  exact Set.ncard_congr' <| (Equiv.mulLeft γ).subtypeEquiv fun _ =>
    (and_congr (mul_mem_cancel_left hγ) (preservesOrder_of_mem hγ).shields_iff).symm

/-- The layers number the crossings along a chord. -/
theorem IsArc.layers_le_iff (h : T.IsArc (a, b)) (hγ : γ ∈ T.crossers (x, y) (a, b))
    (hδ : δ ∈ T.crossers (x, y) (a, b)) :
    T.layers x (γ a) (γ b) ≤ T.layers x (δ a) (δ b) ↔ Shields x (γ a) (γ b) (δ a) (δ b) := by
  have finite {γ : Perm Cusp} (hγ : γ ∈ T.crossers (x, y) (a, b)) :
      {δ | δ ∈ T.deck ∧ Shields x (δ a) (δ b) (γ a) (γ b)}.Finite :=
    (T.finite_crossers (x, y) (a, b)).subset fun _ k => ⟨k.1, k.2.linked hγ.2⟩
  rw [layers_image hγ.1, layers_image hδ.1]
  refine ⟨fun le => by_contra fun no => le.not_gt ?_, fun k =>
    Set.ncard_le_ncard (fun _ m => ⟨m.1, m.2.trans k⟩) (finite hδ)⟩
  have apart := h.apart.congr (sameArc_smul hγ.1 _) (sameArc_smul hδ.1 _)
  have k := (shields_total hγ.2 hδ.2 apart.not_linked).resolve_left no
  exact Set.ncard_lt_ncard ⟨fun _ m => ⟨m.1, m.2.trans k⟩, fun sub => no (sub ⟨hγ.1, .refl⟩).2⟩ (finite hγ)

/-- Counting from both ends of a chord up to one crossing counts that one twice and every other once. -/
theorem IsArc.layers_add_layers (h : T.IsArc (a, b)) (l : Linked x y a b) :
    T.layers x a b + T.layers y a b = T.arcInter (x, y) (a, b) + 1 := by
  have finite := T.finite_crossers (x, y) (a, b)
  rw [layers, layers, ← Set.ncard_union_add_ncard_inter _ _ (finite.subset fun _ k => ⟨k.1, Shields.linked k.2 l⟩)
    (finite.subset fun _ k => ⟨k.1, (Shields.linked k.2 l.swap_left).swap_left⟩), arcInter,
    ← Set.ncard_singleton (1 : Perm Cusp)]
  congr 2 <;> refine Set.ext fun δ => ⟨?_, ?_⟩
  · rintro (k | k)
    exacts [⟨k.1, k.2.linked l⟩, ⟨k.1, (k.2.linked l.swap_left).swap_left⟩]
  · exact fun k => (shields_total l k.2 (h.apart δ k.1)).symm.imp (⟨k.1, ·⟩) (⟨k.1, ·.reverse k.2⟩)
  · exact fun ⟨k, k'⟩ => eq_of_shields k.1 (one_mem _) h.ne k.2 (k'.2.reverse l.swap_left)
  · rintro rfl
    exact ⟨⟨one_mem _, .refl⟩, one_mem _, .refl⟩

/-- Two lifts are equally far apart along all chords that cross both. Here `x` and `y` are ends of two such chords. -/
theorem IsArc.layers_add_layers_eq {x' y' : Cusp} (h : T.IsArc (a, b)) (hγ : γ ∈ T.deck) (l : Linked x y a b)
    (hx : Linked x x' a b) (hx' : Linked x x' (γ a) (γ b)) (hy : Linked y y' a b) (hy' : Linked y y' (γ a) (γ b)) :
    T.layers x (γ a) (γ b) + T.layers y (γ a) (γ b) = T.layers x a b + T.layers y a b := by
  have l' : Linked x y (γ a) (γ b) := by
    by_picture [l, shields_total hx hx' (h.apart γ hγ), shields_total hy hy' (h.apart γ hγ), hx'.ne_right]
  have same : T.SameArc (a, b) (γ a, γ b) := ⟨γ, hγ, rfl, rfl⟩
  rw [h.layers_add_layers l, (h.congr same).layers_add_layers l', arcInter_congr (.refl _) same]

end Triangulation

end MappingClasses
