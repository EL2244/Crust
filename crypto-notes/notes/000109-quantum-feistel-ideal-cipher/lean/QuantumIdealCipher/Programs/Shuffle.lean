import QuantumIdealCipher.Oracles.Tables

/-! # Adding an entry to a table

One step of the Fisher–Yates shuffle is a bijection from the tables that hold `A` to those that hold `A` and one
more entry. It is `Arranged.insert`, and `Arranged.of_insert` is its inverse. -/

noncomputable section
namespace QuantumIdealCipher.Table
open Function
variable {σ : Shape} {s t : ℕ} {V : Type} [Zero V] {A : Set (Entry σ V)} {e : Entry σ V}
  {cell : Fin s → Option (Entry σ V)} {dice : (i : Fin s) → Fin (i + 1)}

/-- The table with the given cells and dice. -/
def of (cell : Fin s → Option (Entry σ V)) (dice : (i : Fin s) → Fin (i + 1)) : Table σ s V :=
  ((fun i => (cell i).map Entry.tag, dice), fun k => (cell k.1).elim 0 (·.word k.2))

/-- The first `t` cells hold the entries of `A`, each once. -/
structure Arranged (cell : Fin s → Option (Entry σ V)) (dice : (i : Fin s) → Fin (i + 1)) (t : ℕ)
    (A : Set (Entry σ V)) : Prop where
  fits : t ≤ s
  empty : ∀ i, cell i = none ↔ t ≤ i.val
  die : ∀ i : Fin s, i.val < t → dice i = 0
  once : ∀ i j e, cell i = some e → cell j = some e → i = j
  mem : ∀ e, e ∈ A ↔ ∃ i, cell i = some e

/-- This says in terms of cells what `Table.Holds` says in terms of a list. -/
theorem Arranged.lists (h : Arranged cell dice t A) :
    ∃ l, (of cell dice).Lists l ∧ l.Nodup ∧ {e | e ∈ l} = A ∧ l.length = t := by
  have occupied (i : Fin t) : ∃ e, cell (i.castLE h.fits) = some e :=
    Option.ne_none_iff_exists'.1 fun hi => absurd ((h.empty _).1 hi) (by simp)
  choose f hf using occupied
  have get (i : Fin s) : (List.ofFn f)[i.val]? = cell i := by
    by_cases hi : i.val < t
    · simpa [hi] using (hf ⟨i, hi⟩).symm
    · simp [hi, (h.empty i).2 (by omega)]
  refine ⟨List.ofFn f, ⟨by simpa using h.fits, fun i => by rw [get]; rfl, fun i p => by rw [get]; rfl,
    fun i hi => h.die i (by simpa using hi)⟩, ?_, ?_, by simp⟩
  · exact List.nodup_ofFn.2 fun i j hij => Fin.castLE_injective h.fits (h.once _ _ _ (hf i) (hij ▸ hf j))
  · ext e
    rw [h.mem, Set.mem_ofPred_eq]
    refine ⟨fun he => ?_, fun ⟨i, hi⟩ => List.mem_of_getElem? ((get i).trans hi)⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact ⟨_, hf i⟩

theorem Arranged.holds (h : Arranged cell dice t A) : (of cell dice).Holds A :=
  h.lists.imp fun _ hl => ⟨hl.1, hl.2.1, hl.2.2.1⟩

theorem Arranged.encard_eq (h : Arranged cell dice t A) : A.encard = t := by
  classical
  obtain ⟨l, -, nodup, rfl, rfl⟩ := h.lists
  rw [← List.toFinset_card_of_nodup nodup, ← Set.encard_coe_eq_coe_finsetCard, List.coe_toFinset]

theorem Holds.arranged {T : Table σ s V} (h : T.Holds A) :
    ∃ cell dice t, Arranged cell dice t A ∧ T = of cell dice := by
  obtain ⟨l, hl, nodup, rfl⟩ := h
  refine ⟨fun i => l[i.val]?, T.1.2, l.length, ⟨hl.fits, by simp, hl.die, fun i j e hi hj => ?_, fun e => ?_⟩,
    Prod.ext (Prod.ext (funext hl.tag) rfl) (funext fun k => hl.word k.1 k.2)⟩
  · obtain ⟨_, hi⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.1 hj
    exact Fin.ext (nodup.getElem_inj_iff.1 (hi.trans hj.symm))
  · refine ⟨fun he => ?_, fun ⟨i, hi⟩ => List.mem_of_getElem? hi⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨⟨i, hi.trans_le hl.fits⟩, List.getElem?_eq_getElem hi⟩

omit [Zero V]

/-- The new entry goes to cell `p`, and the entry that was there goes to the first empty cell `top`. -/
theorem Arranged.insert {top p : Fin s} (h : Arranged cell dice top A) (new : e ∉ A) (hp : p.val ≤ top.val) :
    Arranged (update (update cell top (cell p)) p (some e)) (update dice top 0) (top + 1) (insert e A) := by
  obtain ⟨-, empty, die, once, mem⟩ := h
  have absent (i) : cell i ≠ some e := fun hi => new ((mem e).2 ⟨i, hi⟩)
  have hole : cell top = none := (empty top).2 le_rfl
  refine {
    fits := top.isLt
    empty i := by grind [update_apply]
    die i hi := ?_
    once i j e' := by grind [update_apply]
    mem e' := ?_ }
  · obtain rfl | other := eq_or_ne i top
    · simp
    · rw [update_of_ne other]
      exact die i (by grind)
  · simp only [Set.mem_insert_iff, mem, update_apply]
    refine ⟨?_, by grind⟩
    rintro (rfl | ⟨i, hi⟩)
    · exact ⟨p, by simp⟩
    · exact ⟨if i = p then top else i, by grind⟩

/-- The last entry takes the place of one that is removed, and the die of its cell records that place. -/
theorem Arranged.remove {top p : Fin s} (h : Arranged cell dice (top + 1) (Insert.insert e A)) (new : e ∉ A)
    (hp : cell p = some e) (place : Fin (top + 1)) :
    Arranged (update (update cell p (cell top)) top none) (update dice top place) top A := by
  obtain ⟨-, empty, die, once, mem⟩ := h
  simp only [Set.mem_insert_iff] at mem
  have occupied := empty p
  refine {
    fits := top.isLt.le
    empty i := by grind [update_apply]
    die i hi := (update_of_ne (Fin.ne_of_lt hi) ..).trans (die i (by omega))
    once i j e' := by grind [update_apply]
    mem e' := ⟨fun he => ?_, fun ⟨i, hi⟩ => ?_⟩ }
  · obtain ⟨i, hi⟩ := (mem e').1 (.inr he)
    exact ⟨if i = top then p else i, by grind [update_apply]⟩
  · obtain ⟨j, other, hj⟩ : ∃ j, j ≠ p ∧ cell j = some e' := ⟨if i = p then top else i, by grind [update_apply]⟩
    exact ((mem e').2 ⟨j, hj⟩).resolve_left fun same => other (once j p e (same ▸ hj) hp)

/-- So every arrangement of the larger set arises by a step of the shuffle. -/
theorem Arranged.of_insert (h : Arranged cell dice t (Insert.insert e A)) (new : e ∉ A) :
    ∃ (cell' : Fin s → Option (Entry σ V)) (dice' : (i : Fin s) → Fin (i + 1)) (top p : Fin s),
      Arranged cell' dice' top A ∧ p.val = dice' top ∧
        cell = update (update cell' top (cell' p)) p (some e) ∧ dice = update dice' top 0 := by
  obtain ⟨p, hp⟩ := (h.mem e).1 (Set.mem_insert _ _)
  have occupied : p.val < t := not_le.1 fun le => by simp [(h.empty p).2 le] at hp
  obtain ⟨top, rfl⟩ : ∃ top : Fin s, t = top + 1 :=
    ⟨⟨t - 1, by have := h.fits; omega⟩, (Nat.sub_add_cancel (by omega)).symm⟩
  refine ⟨_, _, top, p, h.remove new hp ⟨p, occupied⟩, by simp, funext fun i => by grind [update_apply], ?_⟩
  rw [update_idem, ← h.die top (by omega), update_eq_self]

end QuantumIdealCipher.Table
