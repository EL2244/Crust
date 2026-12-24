import MappingClasses.Arcs.Systems

/-!
# Adding arcs to a system

We use two ways to make a new simple arc that crosses no arc of a system. One is to cut off a corner by its third side,
which we call its *ear*. The other is to follow a simple arc until it first meets the system, and then to follow the
system to either side. This gives the *unicorn arcs* in the proof of Lemma 8.3, and with them an induction over all
simple arcs.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T : Triangulation} {a : Chord} {E : Set Chord} {p q r x y b c : Cusp}

/-- The ear of a corner crosses no chord of the system. -/
theorem IsCorner.misses (corner : IsCorner E p q r) (h : T.IsLiftedSystem E) : Misses E p r := fun {u v} mem => by
  have h₁ : u = q → ¬ Ccw r v p := fun eq => corner.empty (eq ▸ mem)
  have h₂ : v = q → ¬ Ccw r u p := fun eq => corner.empty (eq ▸ h.swap_mem mem)
  by_picture [corner.ccw, h.not_linked corner.first mem, h.not_linked corner.second mem, h₁, h₂]

namespace Triangulation

/-- A simple arc that misses a system can be added to it. -/
theorem IsLiftedSystem.insert_of_misses (h : T.IsLiftedSystem E) (arc : T.IsArc (x, y)) (misses : Misses E x y) :
    T.IsArcSystem (insert (x, y) E) :=
  h.isArcSystem.insert arc fun _ => h.apart fun _ => misses

/-- The ear of a corner can be added, unless both sides of the corner are the same oriented arc. -/
theorem IsLiftedSystem.insert_ear (h : T.IsLiftedSystem E) (corner : IsCorner E p q r)
    (ne : ¬ T.SameArc (p, q) (q, r)) : T.IsArcSystem (insert (p, r) E) := by
  refine h.insert_of_misses ⟨corner.ccw.ne₁₃, fun γ hγ => show ¬ Linked p r (γ p) (γ r) from ?_⟩ (corner.misses h)
  have copy := corner.deck h hγ
  have h₁ : ¬ (γ p = q ∧ γ q = r) := fun eq => ne ⟨γ, hγ, eq⟩
  have h₂ : ¬ (γ q = p ∧ γ r = q) := fun eq => ne (.symm ⟨γ, hγ, eq⟩)
  by_picture [corner.ccw, copy.ccw, corner.misses h copy.first, corner.misses h copy.second, copy.misses h corner.first,
    copy.misses h corner.second, h₁, h₂]

/-- Follow a simple arc until it first meets the system, and turn right or left. Both results can be added. -/
theorem IsLiftedSystem.insert_unicorns (h : T.IsLiftedSystem E) (arc : T.IsArc (x, y))
    (first : IsFirstCrossed E x y b c) : T.IsArcSystem (insert (x, b) (insert (x, c) E)) := by
  -- If two copies of the triangle `x b c` overlapped, the copies of the arc that run through them would cross.
  have apart (γ) (hγ : γ ∈ T.deck) :
      ¬ Linked x b (γ x) (γ b) ∧ ¬ Linked x b (γ x) (γ c) ∧ ¬ Linked x c (γ x) (γ c) := by
    have order : Ccw x b c := by by_picture [first.right, first.left]
    have copy := h.apply_mem hγ first.mem
    have free : γ b = b → γ c = c → γ x = x := fun hb hc => by rw [eq_one_of_mem_deck hγ order.ne₂₃ hb hc]; rfl
    have lift := IsLift.of_mem hγ
    by_picture [order, h.not_linked first.mem copy, first.misses_right copy, first.misses_left copy, lift.ccw order,
      Misses.deck first.misses_right h hγ first.mem, Misses.deck first.misses_left h hγ first.mem, free,
      first.right, first.left, lift.ccw first.right, lift.ccw first.left,
      show ¬ Linked x y (γ x) (γ y) from arc.apart γ hγ]
  refine (h.insert_of_misses ⟨first.left.ne₂₃.symm, fun γ hγ => (apart γ hγ).2.2⟩ first.misses_left).insert
    ⟨first.right.ne₁₂, fun γ hγ => (apart γ hγ).1⟩ ?_
  rintro w (rfl | mem)
  exacts [fun γ hγ => (apart γ hγ).2.1, h.apart (fun _ => first.misses_right) mem]

/-- A simple arc that is not an edge is the third side of a triangle whose other two sides together weigh less. -/
theorem IsArc.exists_split (h : T.IsArc (p, r)) (long : ¬ Farey p r) :
    ∃ q, T.IsArcSystem {(p, q), (q, r), (p, r)} ∧ weight p q + weight q r < weight p r := by
  have lifted := h.isArcSystem.lifted
  have self : (p, r) ∈ T.arcs {(p, r)} := subset_arcs rfl
  -- Cut the arc where some edge first meets it.
  obtain ⟨⟨x, y⟩, t, left⟩ := exists_first_edge h.ne long
  dsimp only at t left
  obtain ⟨b, c, first⟩ := lifted.exists_isFirstCrossed (x := y) (y := x) fun misses => by
    by_picture [t.ccw, left, misses self]
  obtain ⟨γ, hγ, ends⟩ : ∃ γ ∈ T.deck, γ b = p ∧ γ c = r ∨ γ b = r ∧ γ c = p := by
    obtain ⟨_, rfl, same | same⟩ := first.mem
    exacts [same.symm.imp fun _ => .imp_right .inl, same.symm.imp fun _ => .imp_right .inr]
  refine ⟨γ y, ?_, ?_⟩
  · have larger := (lifted.insert_unicorns (isArc_of_farey t.farey) first).lifted
    have hb := larger.apply_mem hγ (subset_arcs (.inl rfl))
    have hc := larger.apply_mem hγ (subset_arcs (.inr (.inl rfl)))
    refine larger.isArcSystem.mono ?_
    rintro _ (rfl | rfl | rfl)
    · exact ends.elim (·.1 ▸ larger.swap_mem hb) (·.2 ▸ larger.swap_mem hc)
    · exact ends.elim (·.2 ▸ hc) (·.1 ▸ hb)
    · exact subset_arcs (.inr (.inr self))
  have edge := t.farey.map (deck_le_modular hγ)
  have linked : Linked p r (γ y) (γ x) := by
    by_picture [(IsLift.of_mem hγ).ccw first.right, (IsLift.of_mem hγ).ccw first.left, ends]
  generalize γ y = q, γ x = z at edge linked
  -- An edge that crosses one of the two halves crosses the arc, and does not cross the other half.
  suffices 2 * weight p q + 2 * weight q r < 2 * weight p r by omega
  rw [← ncard_farey_linked, ← ncard_farey_linked, ← ncard_farey_linked,
    ← Set.ncard_union_eq _ (finite_farey_linked ..) (finite_farey_linked ..)]
  · refine Set.ncard_lt_ncard ⟨?_, fun sub => ?_⟩ (finite_farey_linked ..)
    · rintro w (⟨e, k⟩ | ⟨e, k⟩) <;> exact ⟨e, by by_picture [linked, k, edge.not_linked e]⟩
    · rcases @sub (q, z) ⟨edge, linked⟩ with ⟨-, k⟩ | ⟨-, k⟩ <;> by_picture [k]
  · exact Set.disjoint_left.2 fun w k k' => by by_picture [linked, k.2, k'.2, edge.not_linked k.1]

/-- Every simple arc is built from edges by completing triangles. -/
theorem IsArc.induction {P : Chord → Prop} (edge : ∀ x y, Farey x y → P (x, y))
    (triangle : ∀ p q r, T.IsArcSystem {(p, q), (q, r), (p, r)} → weight p q + weight q r < weight p r →
      P (p, q) → P (q, r) → P (p, r)) (h : T.IsArc a) : P a := by
  induction size : weight a.1 a.2 using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases short : Farey a.1 a.2
    · exact edge _ _ short
    obtain ⟨q, system, lt⟩ := h.exists_split short
    exact triangle _ q _ system lt (ih (weight a.1 q) (by omega) (system.isArc (.inl rfl)) rfl)
      (ih (weight q a.2) (by omega) (system.isArc (.inr (.inl rfl))) rfl)

end Triangulation

end MappingClasses
