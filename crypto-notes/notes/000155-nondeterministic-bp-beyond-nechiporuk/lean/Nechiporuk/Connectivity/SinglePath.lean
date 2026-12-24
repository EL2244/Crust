import Nechiporuk.Connectivity.CycleCovers

/-!
# A graph with one candidate path (8.1)

Suppose that every arc either is a step of one given path, or leads from a left vertex to a right vertex and has an end
outside the path. Arcs of the second kind offer no short cut and close no cycle. So connectivity, matching and
nonsingularity all hold exactly if every step of the path is present.
-/

namespace Nechiporuk.Connectivity

open Finset

variable {V L : Type} [Field L] {x : V × V → Bool} {v : ℕ → V} {T : ℕ} {left : V → Prop}

/-- The vertex `u` is not among `v 0`, …, `v T`. -/
def OffPath (v : ℕ → V) (T : ℕ) (u : V) : Prop := ∀ τ ≤ T, v τ ≠ u

/-- `v 0`, …, `v T` is the only candidate for a path in the graph `x`. -/
structure OnlyCandidate (x : V × V → Bool) (v : ℕ → V) (T : ℕ) (left : V → Prop) : Prop where
  injective : ∀ τ ≤ T, ∀ τ' ≤ T, v τ = v τ' → τ = τ'
  arcs : ∀ u w, x (u, w) → (∃ τ < T, u = v τ ∧ w = v (τ + 1)) ∨ left u ∧ ¬ left w ∧ (OffPath v T u ∨ OffPath v T w)

namespace OnlyCandidate

/-- An arc from the path leads to the next vertex, or to a right vertex outside the path. -/
theorem from_path (h : OnlyCandidate x v T left) {τ : ℕ} (hτ : τ ≤ T) {w : V} (arc : x (v τ, w)) :
    τ < T ∧ w = v (τ + 1) ∨ OffPath v T w ∧ ¬ left w := by
  obtain ⟨τ', hτ', same, rfl⟩ | ⟨-, right, off⟩ := h.arcs _ _ arc
  · obtain rfl := h.injective τ hτ τ' hτ'.le same
    exact .inl ⟨hτ', rfl⟩
  · exact .inr ⟨off.resolve_left fun off => off τ hτ rfl, right⟩

/-- An arc from outside the path leads from left to right. -/
theorem from_outside (h : OnlyCandidate x v T left) {u w : V} (off : OffPath v T u) (arc : x (u, w)) :
    left u ∧ ¬ left w := by
  obtain ⟨τ, hτ, rfl, -⟩ | ⟨l, r, -⟩ := h.arcs _ _ arc
  exacts [(off τ hτ.le rfl).elim, ⟨l, r⟩]

theorem present_of_reaches (h : OnlyCandidate x v T left) (path : Reaches (v 0) (v T) x) : ∀ τ < T, x (v τ, v (τ + 1)) := by
  have reached {u : V} (path : Reaches (v 0) u x) :
      (∃ τ ≤ T, u = v τ ∧ ∀ τ' < τ, x (v τ', v (τ' + 1))) ∨ OffPath v T u ∧ ¬ left u := by
    induction path with
    | refl => exact .inl ⟨0, by simp⟩
    | tail _ arc ih =>
      obtain ⟨τ, hτ, rfl, before⟩ | ⟨off, right⟩ := ih
      · refine (h.from_path hτ arc).imp_left ?_
        rintro ⟨lt, rfl⟩
        exact ⟨τ + 1, lt, rfl, Nat.forall_lt_succ_right.2 ⟨before, arc⟩⟩
      · exact (right (h.from_outside off arc).1).elim
  obtain ⟨τ, hτ, same, before⟩ | ⟨off, -⟩ := reached path
  exacts [h.injective T le_rfl τ hτ same ▸ before, (off T le_rfl rfl).elim]

variable [Fintype V] [DecidableEq V]

theorem nonsingular (h : OnlyCandidate x v T left) (present : ∀ τ < T, x (v τ, v (τ + 1))) :
    Nonsingular L (v 0) (v T) x := by
  intro z hz
  have outside {u : V} (off : OffPath v T u) (successors : ∀ w, x (u, w) → z w = 0) : z u = 0 := by
    have row := hz.row u (off T le_rfl).symm
    rwa [sum_eq_zero fun w _ => ite_eq_right_iff.2 fun arc => successors w arc.2, add_zero] at row
  -- A vector in the kernel vanishes at the dead ends, then along the path, and then everywhere.
  have dead_end {u : V} (off : OffPath v T u) (right : ¬ left u) : z u = 0 :=
    outside off fun w arc => (right (h.from_outside off arc).1).elim
  have along (τ : ℕ) (hτ : τ ≤ T) : z (v τ) = 0 := by
    induction τ with
    | zero => exact hz.source
    | succ τ ih =>
      have le : τ ≤ T := by omega
      have row := hz.row (v τ) fun same => by have := h.injective τ le T le_rfl same; omega
      rwa [ih le, zero_add, Fintype.sum_eq_single (v (τ + 1)) fun w ne => ite_eq_right_iff.2 fun arc => ?_,
        ite_eq_left ⟨fun same => by have := h.injective τ le _ hτ same; omega, present τ hτ⟩] at row
      exact (h.from_path le arc.2).elim (fun next => (ne next.2).elim) fun dead => dead_end dead.1 dead.2
  have of_outside {u : V} (zero : OffPath v T u → z u = 0) : z u = 0 :=
    by_contra fun ne => ne (zero fun τ hτ same => ne (same ▸ along τ hτ))
  exact fun u => of_outside fun off => outside off fun w arc =>
    of_outside fun off' => dead_end off' (h.from_outside off arc).2

/-- **(8.1), and Step 5.** -/
theorem accepts_iff (h : OnlyCandidate x v T left) {g : BooleanFunction (V × V)} (hg : DetectsPaths L (v 0) (v T) g) :
    g x ↔ ∀ τ < T, x (v τ, v (τ + 1)) :=
  ⟨fun accepted => h.present_of_reaches (hg.reaches x accepted), fun present => hg.of_nonsingular x (h.nonsingular present)⟩

end OnlyCandidate

end Nechiporuk.Connectivity
