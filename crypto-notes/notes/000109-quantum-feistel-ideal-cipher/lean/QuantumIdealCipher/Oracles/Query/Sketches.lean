import QuantumIdealCipher.Oracles.Query.Costs

/-! # The table of a compressed oracle, on formal variables

The spare words of the empty cells are fresh uniform words, and have no names. So what the registers show is just a set
of entries, in some order (`Sketch.Shows`). -/

noncomputable section
namespace QuantumIdealCipher
open Classical
variable {σ : Shape} {s k : ℕ} {V : Type}

/-- The register is an output word of an empty cell. -/
def Labels.Spare (labels : Labels σ s) (c : Cells σ s) : Prop := labels.1 c.1 = none ∧ ∃ l, c.2 = σ.answered false l

/-- The registers of a compressed oracle between queries. -/
def Table.sketch (T : Table σ s V) : Sketch (Hidden σ s) (Cells σ s) V :=
  ((T.1, none), fun c => if T.1.Spare c then none else some (T.2 c))

variable [AddCommGroup V]

/-- The registers of a compressed oracle hold the entries `A`. -/
def Sketch.Shows (r : Sketch (Hidden σ s) (Cells σ s) V) (A : Set (Entry σ V)) : Prop :=
  ∃ T : Table σ s V, T.Holds A ∧ r = T.sketch

variable {T : Table σ s V} {A : Set (Entry σ V)}

/-! ## `Holds` and `Filled` differ only in the spare words -/

theorem Table.Lists.cell {l : List (Entry σ V)} (h : T.Lists l) (i : Fin s) : T.cell i = l[i.val]? := by
  simp only [Table.cell, h.tag, h.word]
  cases l[i.val]? <;> rfl

theorem Table.Holds.filled (h : T.Holds A) : (∃ k, T.Filled k) ∧ ↑T.content = A := by
  obtain ⟨l, lists, nodup, rfl⟩ := h
  have distinct (i j e) (hi : T.cell i = some e) (hj : T.cell j = some e) : i = j := by
    rw [lists.cell] at hi hj
    exact Fin.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1 nodup).1 (hi.trans hj.symm))
  have filled : T.Filled l.length :=
    ⟨lists.fits, fun i => by simp [lists.tag], distinct, lists.die, fun i unused a => by simp [lists.word, unused]⟩
  refine ⟨⟨_, filled⟩, Set.ext fun e => ?_⟩
  simp only [Finset.mem_coe, Table.mem_content, lists.cell, Set.mem_ofPred_eq, List.mem_iff_getElem?]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i, (List.getElem?_eq_some_iff.1 hi).1.trans_le lists.fits⟩, hi⟩⟩

/-- A word of an empty cell is spare or zero. -/
theorem Table.Filled.word_eq_zero (h : T.Filled k) {i : Fin s} {p : σ.Part} (empty : T.1.1 i = none)
    (named : ¬ T.1.Spare (i, p)) : T.2 (i, p) = 0 := by
  obtain ⟨a, rfl⟩ := (σ.asked_or_answered false p).resolve_right fun spare => named ⟨empty, spare⟩
  exact h.blank i (h.occupied.eq_none.1 empty) a

/-- Without its spare words, a filled table holds its content. -/
theorem Table.Filled.holds (h : T.Filled k) :
    Table.Holds (T.1, fun c => if T.1.Spare c then 0 else T.2 c) T.content := by
  obtain ⟨l, rfl, nodup, get, mem⟩ := h.exists_list
  refine ⟨l, ⟨h.fits, fun i => ?_, fun i p => ?_, h.die⟩, nodup, Set.ext mem⟩
  · rw [get, Table.cell]
    cases T.1.1 i <;> rfl
  · rw [get, Table.cell]
    cases tag : T.1.1 i
    · exact ite_eq_left_iff.2 (h.word_eq_zero tag)
    · simp [Labels.Spare, tag]

/-! ## What the registers show -/

variable {r : Sketch (Hidden σ s) (Cells σ s) V}

theorem Sketch.shows_iff : r.Shows A ↔ ∃ (T : Table σ s V) (k : ℕ), T.Filled k ∧ ↑T.content = A ∧ r = T.sketch := by
  constructor
  · rintro ⟨T, holds, rfl⟩
    obtain ⟨⟨k, filled⟩, content⟩ := holds.filled
    exact ⟨T, k, filled, content, rfl⟩
  · rintro ⟨T, k, filled, rfl, rfl⟩
    refine ⟨_, filled.holds, Prod.ext rfl (funext fun c => ?_)⟩
    by_cases spare : T.1.Spare c <;> simp [Table.sketch, spare]

theorem Sketch.Shows.finite (h : r.Shows A) : A.Finite := by
  obtain ⟨T, k, -, rfl, -⟩ := Sketch.shows_iff.1 h
  exact Finset.finite_toSet _

theorem Sketch.Shows.within (shows : r.Shows A) {m : ℕ} (small : A.ncard ≤ m) : r.1.Within m := by
  obtain ⟨T, k, filled, rfl, rfl⟩ := Sketch.shows_iff.1 shows
  rw [Set.ncard_coe_finset, filled.card_content] at small
  exact ⟨fun i beyond => filled.occupied.eq_none.2 (small.trans beyond), nofun⟩

theorem Sketch.Shows.namedSpan [Module F2 V] (shows : r.Shows A) : namedSpan r.2 = spanOf A := by
  obtain ⟨T, k, filled, rfl, rfl⟩ := Sketch.shows_iff.1 shows
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro v ⟨⟨i, p⟩, hv⟩
    obtain ⟨named, rfl⟩ : ¬ T.1.Spare (i, p) ∧ T.2 (i, p) = v := by simpa [Table.sketch] using hv
    rcases tag : T.1.1 i with _ | t
    · rw [filled.word_eq_zero tag named]
      exact Submodule.zero_mem _
    · have cell : T.cell i = some ⟨t, fun p => T.2 (i, p)⟩ := congrArg (Option.map _) tag
      exact Submodule.subset_span ⟨_, Table.mem_content.2 ⟨i, cell⟩, p, rfl⟩
  · rintro v ⟨e, he, p, rfl⟩
    obtain ⟨i, cell⟩ := Table.mem_content.1 he
    obtain ⟨t, tag, rfl⟩ := Option.map_eq_some_iff.1 cell
    exact ⟨(i, p), ite_eq_right fun spare => Option.some_ne_none _ (tag.symm.trans spare.1)⟩

end QuantumIdealCipher
