import QuantumIdealCipher.Oracles.Query.Sketches

/-! # Tables that hold the same set

They differ only in the order of their cells and in their unused dice. A table with few entries holds them in its first
cells, which form a smaller table. -/

noncomputable section
namespace QuantumIdealCipher
variable {σ : Shape} {s s' : ℕ} {V : Type} {A : Set (Entry σ V)}

/-- The labels of an empty table, with all its dice showing zero. -/
def noLabels : Labels σ s := (fun _ => none, fun _ => 0)

/-- A compressed oracle holds no entry and is not in the middle of a query. -/
def Hidden.Unused (c : Hidden σ s) : Prop := (∀ i, c.1.1 i = none) ∧ c.2 = none

theorem Hidden.unused_noLabels : Hidden.Unused ((noLabels, none) : Hidden σ s) := ⟨fun _ => rfl, rfl⟩

namespace Table
variable {T T' : Table σ s V} {π : Equiv.Perm (Fin s)}

/-- Cell `i` of `T'` holds what cell `π i` of `T` holds. -/
structure Reorders (T' T : Table σ s V) (π : Equiv.Perm (Fin s)) : Prop where
  tag : ∀ i, T'.1.1 i = T.1.1 (π i)
  word : ∀ c, T'.2 c = T.2 (π c.1, c.2)

theorem Reorders.symm (h : T'.Reorders T π) : T.Reorders T' π.symm := ⟨by simp [h.tag], by simp [h.word]⟩

theorem Reorders.cell (h : T'.Reorders T π) (i : Fin s) : T'.cell i = T.cell (π i) := by
  simp only [Table.cell, h.tag, h.word]

theorem Reorders.sketch (h : T'.Reorders T π) (c : Cells σ s) : T'.sketch.2 c = T.sketch.2 (π c.1, c.2) := by
  simp only [Table.sketch, Labels.Spare, h.tag, h.word]
  congr

variable [AddCommGroup V]

theorem Holds.word_eq_zero (h : T.Holds A) {c : Cells σ s} (empty : T.1.1 c.1 = none) : T.2 c = 0 := by
  obtain ⟨l, lists, -⟩ := h
  rw [lists.tag, Option.map_eq_none_iff] at empty
  rw [lists.word c.1 c.2, empty]
  rfl

theorem Holds.no_tag (h : T.Holds ∅) (i : Fin s) : T.1.1 i = none := by
  obtain ⟨l, lists, -, nothing⟩ := h
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun e => (Set.ext_iff.1 nothing e).1
  exact lists.tag i

theorem Holds.no_word (h : T.Holds ∅) (c : Cells σ s) : T.2 c = 0 := h.word_eq_zero (h.no_tag c.1)

/-- An empty table is determined by its dice. -/
theorem Holds.exists_dice (h : T.Holds ∅) : ∃ dice, T = ((fun _ => none, dice), 0) :=
  ⟨T.1.2, Prod.ext (Prod.ext (funext h.no_tag) rfl) (funext h.no_word)⟩

theorem holds_nothing {labels : Labels σ s} (empty : ∀ i, labels.1 i = none) :
    Table.Holds ((labels, 0) : Table σ s V) ∅ :=
  ⟨[], ⟨Nat.zero_le _, empty, fun _ _ => rfl, nofun⟩, .nil, by simp⟩

/-! ## The order of the cells -/

theorem Holds.reorders_of_empty (h : T.Holds ∅) (h' : T'.Holds ∅) : T'.Reorders T 1 :=
  ⟨by simp [h.no_tag, h'.no_tag], by simp [h.no_word, h'.no_word]⟩

/-- Two orders of the same short list differ by a permutation of the first `s` places. -/
theorem exists_perm_getElem? {α : Type} {l l' : List α} (perm : l'.Perm l) (fits : l'.length ≤ s) :
    ∃ π : Equiv.Perm (Fin s), ∀ i, l[(π i).val]? = l'[i.val]? := by
  classical
  let π : Equiv.Perm (Fin l'.length) :=
    .trans (.ofBijective _ ⟨perm.idxBij_injective, perm.idxBij_surjective⟩) (finCongr perm.length_eq.symm)
  refine ⟨π.viaEmbedding (Fin.castLEEmb fits), fun i => ?_⟩
  by_cases listed : i ∈ Set.range (Fin.castLEEmb fits)
  · obtain ⟨i, rfl⟩ := listed
    rw [π.viaEmbedding_apply]
    change l[(perm.idxBij i).val]? = l'[i.val]?
    rw [List.getElem?_eq_getElem i.2, ← perm.getElem_idxBij_eq_getElem, List.getElem?_eq_getElem]
  · have later : l'.length ≤ i := not_lt.1 fun lt => listed ⟨⟨i, lt⟩, rfl⟩
    simp [π.viaEmbedding_apply_of_notMem _ _ listed, later, ← perm.length_eq]

theorem Holds.exists_reorders (h : T.Holds A) (h' : T'.Holds A) : ∃ π, T'.Reorders T π := by
  obtain ⟨l, lists, nodup, rfl⟩ := h
  obtain ⟨l', lists', nodup', members⟩ := h'
  have perm : l'.Perm l := (List.perm_ext_iff_of_nodup nodup' nodup).2 (Set.ext_iff.1 members)
  obtain ⟨π, same⟩ := exists_perm_getElem? perm lists'.fits
  exact ⟨π, fun i => by rw [lists.tag, lists'.tag, same], fun c => by rw [lists.word, lists'.word c.1 c.2, same]⟩

theorem finite_holds (A : Set (Entry σ V)) : {T : Table σ s V | T.Holds A}.Finite := by
  rcases Set.eq_empty_or_nonempty {T : Table σ s V | T.Holds A} with none | ⟨T, h⟩
  · exact none ▸ Set.finite_empty
  let reordered (p : Labels σ s × Equiv.Perm (Fin s)) : Table σ s V := (p.1, fun c => T.2 (p.2 c.1, c.2))
  refine (Set.finite_range reordered).subset fun T' h' => ?_
  obtain ⟨π, reorders⟩ := Holds.exists_reorders h h'
  exact ⟨(T'.1, π), Prod.ext rfl (funext reorders.word).symm⟩

end Table

/-! ## The front of a table -/

/-- The control data of the cells from `s` on. -/
abbrev LaterLabels (σ : Shape) (s s' : ℕ) : Type := (i : {i : Fin s' // s ≤ i.val}) → Option σ.Tag × Fin (i.val + 1)

/-- Separates the labels of the first `s` cells from the others. -/
def Labels.cut (le : s ≤ s') : Labels σ s' ≃ Labels σ s × LaterLabels σ s s' where
  toFun l := ((fun i => l.1 (i.castLE le), fun i => l.2 (i.castLE le)), fun i => (l.1 i, l.2 i))
  invFun l :=
    (fun i => if h : i.val < s then l.1.1 ⟨i, h⟩ else (l.2 ⟨i, Nat.le_of_not_lt h⟩).1,
      fun i => if h : i.val < s then l.1.2 ⟨i, h⟩ else (l.2 ⟨i, Nat.le_of_not_lt h⟩).2)
  left_inv l := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> exact dite_eq_iff'.2 ⟨fun _ => rfl, fun _ => rfl⟩
  right_inv l :=
    Prod.ext (Prod.ext (funext fun i => dite_eq_left i.2) (funext fun i => dite_eq_left i.2))
      (funext fun i => Prod.ext (dite_eq_right (Nat.not_lt.2 i.2)) (dite_eq_right (Nat.not_lt.2 i.2)))

namespace Table
variable (le : s ≤ s') {T : Table σ s' V}

/-- The first `s` cells, as a table. -/
def firstCells (T : Table σ s' V) : Table σ s V := ((Labels.cut le T.1).1, fun c => T.2 (c.1.castLE le, c.2))

variable [AddCommGroup V]

/-- The cells from `s` on are empty. -/
structure EndsBy (T : Table σ s' V) (s : ℕ) : Prop where
  tag : ∀ i : Fin s', s ≤ i.val → T.1.1 i = none
  word : ∀ i : Fin s', s ≤ i.val → ∀ p, T.2 (i, p) = 0

theorem Holds.firstCells (h : T.Holds A) (small : A.ncard ≤ s) : (T.firstCells le).Holds A ∧ T.EndsBy s := by
  classical
  obtain ⟨l, lists, nodup, rfl⟩ := h
  rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup nodup] at small
  have front : (T.firstCells le).Lists l :=
    ⟨small, fun _ => lists.tag _, fun i => lists.word (i.castLE le), fun i => lists.die (i.castLE le)⟩
  refine ⟨⟨l, front, nodup, rfl⟩, fun i hi => ?_, fun i hi => ?_⟩
  · simp [lists.tag, List.getElem?_eq_none (small.trans hi)]
  · simp [lists.word, List.getElem?_eq_none (small.trans hi)]

theorem Holds.of_firstCells (h : (T.firstCells le).Holds A) (ends : T.EndsBy s) : T.Holds A := by
  obtain ⟨l, lists, rest⟩ := h
  have later {i : Fin s'} (hi : s ≤ i.val) : l[i.val]? = none := List.getElem?_eq_none (lists.fits.trans hi)
  refine ⟨l, ⟨lists.fits.trans le, fun i => ?_, fun i p => ?_, fun i hi => ?_⟩, rest⟩
  · rcases lt_or_ge i.val s with hi | hi
    · exact lists.tag ⟨i, hi⟩
    · exact later hi ▸ ends.tag i hi
  · rcases lt_or_ge i.val s with hi | hi
    · exact lists.word ⟨i, hi⟩ p
    · exact later hi ▸ ends.word i hi p
  · exact lists.die ⟨i, hi.trans_le lists.fits⟩ hi

/-- The front of a table may be replaced. -/
theorem EndsBy.exists_with_front (ends : T.EndsBy s) (front : Table σ s V) :
    ∃ T' : Table σ s' V, T'.firstCells le = front ∧ T'.EndsBy s ∧ (Labels.cut le T'.1).2 = (Labels.cut le T.1).2 := by
  obtain ⟨labels, cut⟩ := (Labels.cut le).surjective (front.1, (Labels.cut le T.1).2)
  refine ⟨(labels, fun c => if h : c.1.val < s then front.2 (⟨c.1, h⟩, c.2) else 0), ?_, ⟨?_, ?_⟩, ?_⟩
  · exact Prod.ext (congrArg Prod.fst cut :) (funext fun c => dite_eq_left c.1.2)
  · exact fun i hi => (congrArg (fun l => (l.2 ⟨i, hi⟩).1) cut).trans (ends.tag i hi)
  · exact fun _ hi _ => dite_eq_right (Nat.not_lt.2 hi)
  · exact (congrArg Prod.snd cut :)

end Table
end QuantumIdealCipher
