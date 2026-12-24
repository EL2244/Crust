import QuantumIdealCipher.Oracles.Tables

/-! # Where an entry goes

This file is about the control data of a table. The first empty cell and the face of its die make a *spot*, which says
where the next entry will go. If an entry is already there, the spot that would have put it there can be read off from
its position. A search finds the one or the other. -/

noncomputable section
namespace QuantumIdealCipher
open Classical
variable {σ : Shape} {s k : ℕ}

/-- A cell, and a face of its die. -/
abbrev Spot (s : ℕ) : Type := Σ t : Fin s, Fin (t + 1)

namespace Spot
variable (spot : Spot s)

/-- The cell that the die points to. -/
def target : Fin s := ⟨spot.2, spot.2.2.trans_le spot.1.2⟩

/-- Exchanges the cell with its target. -/
def swap : Equiv.Perm (Fin s) := .swap spot.1 spot.target

@[simp] theorem swap_swap (i : Fin s) : spot.swap (spot.swap i) = i := Equiv.swap_apply_self _ _ _

theorem swap_of_lt {i : Fin s} (h : spot.1.val < i) : spot.swap i = i :=
  Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h.ne') (Fin.ne_of_val_ne (spot.2.2.trans_le h).ne')

theorem swap_lt (i : Fin s) : (spot.swap i).val < spot.1 + 1 ↔ i.val < spot.1 + 1 := by
  have stays (i : Fin s) (h : (spot.swap i).val < spot.1 + 1) : i.val < spot.1 + 1 := by
    by_contra beyond
    rw [spot.swap_of_lt (by omega)] at h
    exact beyond h
  exact ⟨stays i, fun h => stays _ (by rwa [swap_swap])⟩

theorem swap_eq (i : Fin s) : spot.swap i = spot.1 ↔ i = spot.target := by
  rw [swap, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

end Spot

namespace Labels

/-! ## Searching -/

/-- Exactly the first `k` cells are occupied. -/
def Occupied (c : Labels σ s) (k : ℕ) : Prop := ∀ i : Fin s, c.1 i ≠ none ↔ i.val < k

theorem Occupied.eq_none {c : Labels σ s} (h : c.Occupied k) {i : Fin s} : c.1 i = none ↔ k ≤ i.val := by
  rw [← not_lt, ← h i, not_not]

theorem Occupied.unique {c : Labels σ s} {k' : ℕ} (h : c.Occupied k) (h' : c.Occupied k') (hk : k ≤ s) (hk' : k' ≤ s) :
    k = k' := by
  by_contra ne
  have same : min k k' < k ↔ min k k' < k' := (h ⟨min k k', by omega⟩).symm.trans (h' _)
  omega

/-- The result of a search, in which the cells in `hit` match. If one does, the spot is the one that would have put it
there. If none does, it is the spot for a new entry. -/
def Finds (c : Labels σ s) (hit : Fin s → Prop) : Spot s × Bool → Prop
  | (spot, true) => c.Occupied (spot.1 + 1) ∧ ∀ i, hit i ↔ i = spot.target
  | (spot, false) => c.Occupied spot.1 ∧ c.2 spot.1 = spot.2 ∧ ∀ i, ¬ hit i

theorem Finds.unique {c : Labels σ s} {hit : Fin s → Prop} : ∀ {u v}, c.Finds hit u → c.Finds hit v → u = v
  | (⟨t, _⟩, false), (⟨t', _⟩, false), ⟨occupied, die, _⟩, ⟨occupied', die', _⟩ => by
    obtain rfl : t = t' := Fin.ext (occupied.unique occupied' t.2.le t'.2.le)
    exact congrArg (fun face => ((⟨t, face⟩ : Spot s), false)) (die.symm.trans die')
  | (_, false), (_, true), ⟨_, _, miss⟩, ⟨_, hits⟩ => (miss _ ((hits _).2 rfl)).elim
  | (_, true), (_, false), ⟨_, hits⟩, ⟨_, _, miss⟩ => (miss _ ((hits _).2 rfl)).elim
  | (⟨t, face⟩, true), (⟨t', face'⟩, true), ⟨occupied, hits⟩, ⟨occupied', hits'⟩ => by
    obtain rfl : t = t' := Fin.ext (Nat.succ_injective (occupied.unique occupied' t.2 t'.2))
    obtain rfl : face = face' := Fin.ext (congrArg Fin.val ((hits' _).1 ((hits _).2 rfl)) :)
    rfl

/-- The search fails if the table is full, or not in order. -/
def find (c : Labels σ s) (hit : Fin s → Prop) : Option (Spot s × Bool) :=
  if h : ∃ u, c.Finds hit u then some h.choose else none

theorem find_eq_some {c : Labels σ s} {hit : Fin s → Prop} {u : Spot s × Bool} :
    c.find hit = some u ↔ c.Finds hit u := by
  unfold find
  split_ifs with h
  · exact ⟨fun eq => Option.some.inj eq ▸ h.choose_spec, fun finds => congrArg _ (h.choose_spec.unique finds)⟩
  · exact ⟨nofun, fun finds => (h ⟨u, finds⟩).elim⟩

/-! ## Occupying a cell -/

/-- Gives the cell of the spot a tag, erases its die, and moves the tag to the target. -/
def put (tag : σ.Tag) (spot : Spot s) : Equiv.Perm (Labels σ s) :=
  .prodCongr
    ((Equiv.piCongrRight fun i => if i = spot.1 then .swap none (some tag) else .refl _).trans
      (.arrowCongr spot.swap.symm (.refl _)))
    (.piCongrRight (Function.update (fun i : Fin s => Equiv.refl (Fin (i + 1))) spot.1 (.swap spot.2 0)))

theorem put_tag (tag : σ.Tag) (spot : Spot s) (c : Labels σ s) (i : Fin s) :
    (put tag spot c).1 (spot.swap i) = if i = spot.1 then Equiv.swap none (some tag) (c.1 i) else c.1 i := by
  show (if spot.swap (spot.swap i) = spot.1 then Equiv.swap none (some tag) else .refl _)
    (c.1 (spot.swap (spot.swap i))) = _
  rw [spot.swap_swap]
  split_ifs <;> rfl

theorem put_die_self (tag : σ.Tag) (spot : Spot s) (c : Labels σ s) :
    (put tag spot c).2 spot.1 = 0 ↔ c.2 spot.1 = spot.2 := by
  show Function.update (fun i : Fin s => Equiv.refl (Fin (i + 1))) spot.1 _ spot.1 _ = _ ↔ _
  rw [Function.update_self, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

theorem put_die (tag : σ.Tag) {spot : Spot s} (c : Labels σ s) {i : Fin s} (h : i ≠ spot.1) :
    (put tag spot c).2 i = c.2 i := by
  show Function.update (fun i : Fin s => Equiv.refl (Fin (i + 1))) spot.1 _ i _ = _
  rw [Function.update_of_ne h]
  rfl

end Labels
end QuantumIdealCipher
