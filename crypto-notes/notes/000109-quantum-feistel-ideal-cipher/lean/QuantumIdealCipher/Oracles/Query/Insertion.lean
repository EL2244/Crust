import QuantumIdealCipher.Oracles.Families
import QuantumIdealCipher.Oracles.Query.Spots
import QuantumIdealCipher.Background.Forms

/-! # Putting an entry in the table of a compressed oracle

A test circuit cannot prepare a uniform word, so each empty cell comes with one in its output part. To add an entry at
`z`, the oracle writes `z` in the first empty cell, whose spare words become the answer, and moves it to where the die
says. This is a bijection from the tables with no entry at `z` to those with exactly one (`ready_iff_put`), and so it
takes the uniform superposition of the former to that of the latter. -/

noncomputable section
namespace QuantumIdealCipher
open Finset Classical
variable {σ : Shape} {s k : ℕ} {V : Type}

/-- Exchanges the input and the output, for a backward query. -/
def Shape.turn (σ : Shape) (back : Bool) : σ.Part → σ.Part := Sum.map id fun p => (xor p.1 (back && σ.invertible), p.2)

@[simp] theorem Shape.turn_asked (back : Bool) (a : σ.Arg) : σ.turn back (σ.asked back a) = σ.asked false a := by
  cases a <;> simp [turn, asked]

@[simp] theorem Shape.turn_answered (back : Bool) (l : Fin σ.width) :
    σ.turn back (σ.answered back l) = σ.answered false l := by
  simp only [turn, answered, Sum.map_inr, Bool.not_xor_self, Bool.false_and, Bool.not_false]

@[simp] theorem Shape.turn_turn (back : Bool) (p : σ.Part) : σ.turn back (σ.turn back p) = p := by
  cases p <;> simp [turn]

namespace Table
variable (T : Table σ s V) (z : Point σ V) (spot : Spot s)

/-! ## The content of a table -/

/-- The entries in all the cells. -/
def content : Finset (Entry σ V) := (univ.image T.cell).eraseNone

/-- The output words of a cell. In an empty cell these are the spare words. -/
def output (i : Fin s) : σ.Block V := fun l => T.2 (i, σ.answered false l)

/-- The entry in cell `i` matches `z`. -/
def Hit (i : Fin s) : Prop := T.1.1 i = some z.tag ∧ ∀ a, T.2 (i, σ.asked z.back a) = z.word a

variable {T z}

theorem mem_content {e : Entry σ V} : e ∈ T.content ↔ ∃ i, T.cell i = some e := by simp [content]

theorem hit_iff {i : Fin s} : T.Hit z i ↔ ∃ e, T.cell i = some e ∧ e.Matches z := by
  cases tag : T.1.1 i <;> simp [Hit, cell, tag, Entry.Matches, Entry.point, Point.ext_iff, funext_iff]

theorem miss_iff : (∀ i, ¬ T.Hit z i) ↔ ∀ e ∈ T.content, ¬ e.Matches z := by
  simp only [hit_iff, mem_content]
  exact ⟨fun h e ⟨i, hi⟩ hz => h i ⟨e, hi, hz⟩, fun h i ⟨e, hi, hz⟩ => h e ⟨i, hi⟩ hz⟩

variable [AddCommGroup V]

variable (T) in
/-- The first `k` cells hold distinct entries. The other cells hold zero, apart from their spare words. -/
structure Filled (k : ℕ) : Prop where
  fits : k ≤ s
  occupied : T.1.Occupied k
  distinct : ∀ i j e, T.cell i = some e → T.cell j = some e → i = j
  die : ∀ i : Fin s, i.val < k → T.1.2 i = 0
  blank : ∀ i : Fin s, k ≤ i.val → ∀ a, T.2 (i, σ.asked false a) = 0

theorem Filled.cell_eq_none (h : T.Filled k) {i : Fin s} : T.cell i = none ↔ k ≤ i.val := by
  rw [cell, Option.map_eq_none_iff, h.occupied.eq_none]

theorem Filled.lt_of_cell (h : T.Filled k) {i : Fin s} {e : Entry σ V} (cell : T.cell i = some e) : i.val < k :=
  not_le.1 (mt h.cell_eq_none.2 (by simp [cell]))

/-- The entries of a filled table, in the order of the cells. -/
theorem Filled.exists_list (h : T.Filled k) : ∃ l : List (Entry σ V),
    l.length = k ∧ l.Nodup ∧ (∀ i : Fin s, l[i.val]? = T.cell i) ∧ ∀ e, e ∈ l ↔ e ∈ T.content := by
  have occupied (i : Fin k) : ∃ e, T.cell (Fin.castLE h.fits i) = some e :=
    Option.ne_none_iff_exists'.1 (mt h.cell_eq_none.1 (not_le.2 i.2))
  choose entry cell using occupied
  have get (i : Fin s) : (List.ofFn entry)[i.val]? = T.cell i := by
    rw [List.getElem?_ofFn]
    split_ifs with lt
    · exact (cell ⟨i, lt⟩).symm
    · exact (h.cell_eq_none.2 (not_lt.1 lt)).symm
  refine ⟨List.ofFn entry, List.length_ofFn, List.nodup_ofFn.2 fun i j same => ?_, get, fun e => ?_⟩
  · exact Fin.ext (congrArg Fin.val (h.distinct _ _ _ (cell i) ((cell j).trans (congrArg _ same.symm))) :)
  rw [mem_content]
  refine ⟨fun mem => ?_, fun ⟨i, hi⟩ => List.mem_of_getElem? ((get i).trans hi)⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 mem
  exact ⟨_, cell i⟩

theorem Filled.card_content (h : T.Filled k) : T.content.card = k := by
  obtain ⟨l, length, nodup, -, mem⟩ := h.exists_list
  rw [← length, ← List.toFinset_card_of_nodup nodup]
  exact congrArg _ (Finset.ext fun e => by rw [List.mem_toFinset, mem])

/-! ## Adding an entry -/

variable (T z) in
/-- The table has no entry at `z`, and a new one would go to `spot`. -/
structure Ready : Prop where
  filled : T.Filled spot.1
  die : T.1.2 spot.1 = spot.2
  miss : ∀ i, ¬ T.Hit z i

variable (T z) in
/-- Makes an entry at `z` from the cell of the spot, and moves it to the target. -/
def put : Table σ s V :=
  (Labels.put z.tag spot T.1, fun c =>
    if spot.swap c.1 = spot.1 then T.2 (spot.1, σ.turn z.back c.2) + (z.entry 0).word c.2 else T.2 (spot.swap c.1, c.2))

variable {spot} {i : Fin s}

theorem put_surjective (z : Point σ V) (spot : Spot s) (T' : Table σ s V) : ∃ T : Table σ s V, T' = T.put z spot := by
  let words (c : Cells σ s) : V :=
    if c.1 = spot.1 then T'.2 (spot.target, σ.turn z.back c.2) - (z.entry 0).word (σ.turn z.back c.2)
    else T'.2 (spot.swap c.1, c.2)
  refine ⟨((Labels.put z.tag spot).symm T'.1, words), Prod.ext (Equiv.apply_symm_apply _ _).symm (funext fun c => ?_)⟩
  by_cases new : spot.swap c.1 = spot.1
  · simp [put, words, new, ← (spot.swap_eq _).1 new]
  · simp [put, words, new]

theorem tag_put (old : i ≠ spot.1) : (T.put z spot).1.1 (spot.swap i) = T.1.1 i :=
  (Labels.put_tag ..).trans (ite_eq_right old)

theorem word_put (beyond : spot.1.val < i) (p : σ.Part) : (T.put z spot).2 (i, p) = T.2 (i, p) := by
  simp only [put, spot.swap_of_lt beyond, ite_eq_right (Fin.ne_of_val_ne beyond.ne')]

theorem cell_put (old : i ≠ spot.1) : (T.put z spot).cell (spot.swap i) = T.cell i := by
  simp only [cell, put, Labels.put_tag, spot.swap_swap, ite_eq_right old]

theorem hit_put (old : i ≠ spot.1) : (T.put z spot).Hit z (spot.swap i) ↔ T.Hit z i := by
  rw [hit_iff, hit_iff, cell_put old]

/-- The new cell matches `z` exactly if it was blank before. -/
theorem hit_put_self :
    (T.put z spot).Hit z (spot.swap spot.1) ↔ T.1.1 spot.1 = none ∧ ∀ a, T.2 (spot.1, σ.asked false a) = 0 := by
  simp [Hit, put, Labels.put_tag, Equiv.swap_apply_eq_iff]

namespace Ready
variable (h : T.Ready z spot)
include h

theorem notMem (a : σ.Block V) : z.entry a ∉ T.content := fun mem => miss_iff.1 h.miss _ mem (z.entry_matches a)

theorem hit_put_iff : (T.put z spot).Hit z (spot.swap i) ↔ i = spot.1 := by
  refine ⟨fun hit => by_contra fun old => h.miss i ((hit_put old).1 hit), ?_⟩
  rintro rfl
  exact hit_put_self.2 ⟨h.filled.occupied.eq_none.2 le_rfl, h.filled.blank _ le_rfl⟩

theorem cell_put_self : (T.put z spot).cell (spot.swap spot.1) = some (z.entry (T.output spot.1)) := by
  obtain ⟨e, cell, hz⟩ := hit_iff.1 (h.hit_put_iff.2 rfl)
  rw [cell, hz.eq_entry]
  obtain ⟨tag, -, rfl⟩ := Option.map_eq_some_iff.1 cell
  exact congrArg (some ∘ z.entry) (funext fun l => by simp [Entry.answer, put, output])

theorem content_put : (T.put z spot).content = insert (z.entry (T.output spot.1)) T.content := by
  ext e
  rw [mem_insert, mem_content, mem_content, spot.swap.surjective.exists]
  constructor
  · rintro ⟨i, cell⟩
    by_cases new : i = spot.1
    · exact .inl (Option.some.inj (cell.symm.trans (new ▸ h.cell_put_self)))
    · exact .inr ⟨i, (cell_put new).symm.trans cell⟩
  · rintro (rfl | ⟨i, cell⟩)
    · exact ⟨_, h.cell_put_self⟩
    · exact ⟨i, (cell_put (Fin.ne_of_val_ne (h.filled.lt_of_cell cell).ne)).trans cell⟩

theorem filled_put : (T.put z spot).Filled (spot.1 + 1) where
  fits := spot.1.2
  occupied := by
    refine spot.swap.surjective.forall.2 fun i => ?_
    rw [spot.swap_lt]
    by_cases new : i = spot.1
    · simp [new, (h.hit_put_iff.2 rfl).1]
    · have := Fin.val_ne_of_ne new
      rw [tag_put new, h.filled.occupied]
      omega
  distinct i j e hi hj := by
    obtain ⟨i, rfl⟩ := spot.swap.surjective i
    obtain ⟨j, rfl⟩ := spot.swap.surjective j
    have both : i = spot.1 ↔ j = spot.1 := by rw [← h.hit_put_iff, ← h.hit_put_iff, hit_iff, hit_iff, hi, hj]
    by_cases new : i = spot.1
    · rw [new, both.1 new]
    · rw [h.filled.distinct i j e ((cell_put new).symm.trans hi) ((cell_put (mt both.2 new)).symm.trans hj)]
  die i used := by
    obtain rfl | old := eq_or_ne i spot.1
    · exact (Labels.put_die_self ..).2 h.die
    · have := Fin.val_ne_of_ne old
      exact (Labels.put_die _ _ old).trans (h.filled.die i (by omega))
  blank i beyond a := by rw [word_put beyond, h.filled.blank i (by omega)]

end Ready

theorem ready_of_put (filled : (T.put z spot).Filled (spot.1 + 1))
    (hits : ∀ i, (T.put z spot).Hit z (spot.swap i) ↔ i = spot.1) : T.Ready z spot := by
  obtain ⟨empty, zero⟩ := hit_put_self.1 ((hits _).2 rfl)
  have old {i e} (hi : T.cell i = some e) : i ≠ spot.1 := fun new => by simp [cell, new, empty] at hi
  have occupied : T.1.Occupied spot.1 := by
    intro i
    by_cases new : i = spot.1
    · simp [new, empty]
    · have := Fin.val_ne_of_ne new
      rw [← tag_put (z := z) new, filled.occupied, spot.swap_lt]
      omega
  have distinct (i j e) (hi : T.cell i = some e) (hj : T.cell j = some e) : i = j :=
    spot.swap.injective (filled.distinct _ _ e ((cell_put (old hi)).trans hi) ((cell_put (old hj)).trans hj))
  have die (i : Fin s) (used : i.val < spot.1) : T.1.2 i = 0 :=
    (Labels.put_die z.tag _ (Fin.ne_of_val_ne used.ne)).symm.trans (filled.die i (by omega))
  have blank (i : Fin s) (unused : spot.1.val ≤ i) (a) : T.2 (i, σ.asked false a) = 0 := by
    rcases unused.eq_or_lt with new | beyond
    · exact Fin.ext new ▸ zero a
    · rw [← word_put (z := z) beyond, filled.blank i beyond]
  refine ⟨⟨spot.1.2.le, occupied, distinct, die, blank⟩, ?_, fun i hit => ?_⟩
  · exact (Labels.put_die_self z.tag ..).1 (filled.die _ (Nat.lt_succ_self _))
  · obtain ⟨e, cell, -⟩ := hit_iff.1 hit
    exact old cell ((hits i).1 ((hit_put (old cell)).2 hit))

/-- **The tables with exactly one entry at `z` are those that `put` makes from the tables with none.** -/
theorem ready_iff_put :
    T.Ready z spot ↔ (T.put z spot).Filled (spot.1 + 1) ∧ ∀ i, (T.put z spot).Hit z i ↔ i = spot.target := by
  rw [spot.swap.surjective.forall]
  simp only [← spot.swap_eq, spot.swap_swap]
  exact ⟨fun h => ⟨h.filled_put, fun _ => h.hit_put_iff⟩, fun ⟨filled, hits⟩ => ready_of_put filled hits⟩

/-! ## What the search finds -/

theorem Ready.finds (h : T.Ready z spot) : T.1.Finds (T.Hit z) (spot, false) := ⟨h.filled.occupied, h.die, h.miss⟩

theorem Ready.finds_put (h : T.Ready z spot) : (T.put z spot).1.Finds ((T.put z spot).Hit z) (spot, true) :=
  (ready_iff_put.1 h).imp_left (·.occupied)

theorem Filled.ready (h : T.Filled k) (room : k < s) (miss : ∀ e ∈ T.content, ¬ e.Matches z) :
    T.Ready z ⟨⟨k, room⟩, T.1.2 _⟩ :=
  ⟨h, rfl, miss_iff.2 miss⟩

/-- A table in which exactly one entry matches `z` comes from a table with none. -/
theorem Filled.exists_put (h : T.Filled k) {e : Entry σ V} (he : e ∈ T.content)
    (only : ∀ e' ∈ T.content, e'.Matches z ↔ e' = e) :
    ∃ (T₀ : Table σ s V) (spot : Spot s), T₀.Ready z spot ∧ T = T₀.put z spot := by
  obtain ⟨p, cell⟩ := mem_content.1 he
  have used := h.lt_of_cell cell
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let spot : Spot s := ⟨⟨k, h.fits⟩, ⟨p, used⟩⟩
  have hits (i : Fin s) : T.Hit z i ↔ i = spot.target := by
    refine hit_iff.trans ⟨?_, ?_⟩
    · rintro ⟨e', hi, hz⟩
      exact h.distinct i p e ((only e' (mem_content.2 ⟨i, hi⟩)).1 hz ▸ hi) cell
    · rintro rfl
      exact ⟨e, cell, (only e he).2 rfl⟩
  obtain ⟨T₀, eq⟩ := put_surjective z spot T
  exact ⟨T₀, spot, ready_iff_put.2 (eq ▸ ⟨h, hits⟩), eq⟩

/-! ## Changing the spare words -/

/-- Adds `g` to the output part of a cell. -/
def shift (T : Table σ s V) (i : Fin s) (g : σ.Block V) : Table σ s V :=
  (T.1, fun c => T.2 c + ∑ l, if (i, σ.answered false l) = c then g l else 0)

theorem output_shift (i : Fin s) (g : σ.Block V) : (T.shift i g).output i = T.output i + g := by
  ext l
  simp [output, shift, Shape.answered]

theorem shift_shift [Module F2 V] (i : Fin s) (g : σ.Block V) : (T.shift i g).shift i g = T := by
  simp only [shift, add_add_cancel_right]

/-- The spare words play no part in the content of a table. -/
theorem Ready.cell_shift (h : T.Ready z spot) (g : σ.Block V) : (T.shift spot.1 g).cell = T.cell := by
  funext i
  by_cases same : spot.1 = i
  · simp [cell, shift, ← same, h.filled.occupied.eq_none.2 le_rfl]
  · simp [cell, shift, same]

theorem Ready.content_shift (h : T.Ready z spot) (g : σ.Block V) : (T.shift spot.1 g).content = T.content := by
  rw [content, h.cell_shift, content]

theorem Ready.shift (h : T.Ready z spot) (g : σ.Block V) : (T.shift spot.1 g).Ready z spot := by
  obtain ⟨fits, occupied, distinct, die, blank⟩ := h.filled
  refine ⟨⟨fits, occupied, h.cell_shift g ▸ distinct, die, fun i unused a => ?_⟩, h.die, fun i => ?_⟩
  · simp [Table.shift, blank i unused, (σ.asked_ne_answered false a _).symm]
  · rw [hit_iff, h.cell_shift, ← hit_iff]
    exact h.miss i

end Table
end QuantumIdealCipher
