import WalkingOut.Oracle.Eve.Ideal.Runs

/-!
# When two tapes fit into one oracle (Section 10.5, steps 3 and 5)

If no query is an intersection query and no label is created twice, the parties' entries are distinct nodes with
distinct labels (`Apart`). One configuration `x` can then hold both sets of entries (`Merges`). The first property
passes forwards along a run, and the second backwards from its end.

The party whose turn it is has the tape `y` and the notes `D`, and the other party has `y'` and `D'`.
-/

namespace WalkingOut.Oracle.Ideal
open Cryptography Finset Forest
variable {W : Forest} {α : Type} {b b' : Table W} {x y y' : W.Config} {D D' : Notes W} {q : W.Query} {c : W.Cell}
  {p : QueryAlg W.Query W.Answer α} {R : W.Cell → Prop} {U : Finset W.Cell} {Z : Finset W.Label} {γ : ℕ}

/-- The query `e.2`, asked with the notes `e.1`, is not an intersection query, and creates no label that was seen
before. -/
structure Safe (b : Table W) (y y' : W.Config) (D' : Notes W) (e : Notes W × W.Query) : Prop where
  noIntersection : ¬Intersects b (items y' D') e.2
  noClash : ¬Clash b y (D'.seen ∪ b.Z) e

theorem Safe.child_is_new (safe : Safe b y y' D' (D, .inl c)) (new : IsNew b D c) :
    child y c ∉ D.seen ∪ (D'.seen ∪ b.Z) := fun old => safe.noClash ⟨c, rfl, new, old⟩

/-! ## The entries stay apart -/

/-- One party's entries lie outside the restriction, and have distinct labels that it has seen. -/
structure WellFormed (b : Table W) (y : W.Config) (D : Notes W) : Prop where
  free : ∀ c ∈ D.entries, ¬Fixed b.U c
  seen : ∀ c ∈ D.entries, child y c ∈ D.seen
  outside : ∀ c ∈ D.entries, child y c ∉ b.Z
  tossed : ∀ c, D.tossed c → c ∈ D.entries
  distinct : ∀ c ∈ D.entries, ∀ d ∈ D.entries, child y c = child y d → c = d

/-- Both parties' notes are well formed, and they share no cell and no label. -/
structure Apart (b : Table W) (y y' : W.Config) (D D' : Notes W) : Prop where
  own : WellFormed b y D
  other : WellFormed b y' D'
  cells : ∀ c ∈ D.entries, c ∉ D'.entries
  labels : ∀ c ∈ D.entries, ∀ d ∈ D'.entries, child y c ≠ child y' d

/-- The entries of the two parties are apart, when the party `S` has the tape `y S` and the notes `D S`. -/
def TapesApart (b : Table W) (y : Bool → W.Config) (D : Bool → Notes W) : Prop := ∀ S, Apart b (y S) (y !S) (D S) (D !S)

theorem Apart.symm (apart : Apart b y y' D D') : Apart b y' y D' D :=
  ⟨apart.other, apart.own, fun c other own => apart.cells c own other,
    fun c other d own => (apart.labels d own c other).symm⟩

/-- Empty notes are apart. -/
theorem Apart.of_empty {heights : W.Label → ℕ → Prop} {seen : Finset W.Label} :
    Apart b y y' ⟨∅, fun _ => False, heights, seen⟩ ⟨∅, fun _ => False, heights, seen⟩ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp

/-- Of the table, only the restriction matters. -/
theorem Apart.table (apart : Apart b y y' D D') (cells : b'.U = b.U) (labels : b'.Z = b.Z) : Apart b' y y' D D' :=
  have transfer {y D} (h : WellFormed b y D) : WellFormed b' y D :=
    ⟨cells ▸ h.free, h.seen, labels ▸ h.outside, h.tossed, h.distinct⟩
  ⟨transfer apart.own, transfer apart.other, apart.cells, apart.labels⟩

/-- What holds for the old entries, and for the new one if there is one, holds for all entries after the query. -/
theorem forall_entries_record {P : W.Cell → Prop} (old : ∀ c ∈ D.entries, P c)
    (new : ∀ c, q = .inl c → IsNew b D c → P c) : ∀ c ∈ (record b y D q).entries, P c :=
  fun c entry => (mem_entries_record.1 entry).elim (old c) fun h => new c h.1 h.2

protected theorem WellFormed.record (h : WellFormed b y D) (safe : Safe b y y' D' (D, q)) :
    WellFormed b y (record b y D q) where
  free := forall_entries_record h.free fun _ _ new => new.free
  seen := forall_entries_record (fun c old => seen_record (h.seen c old)) fun _ asked new => asked ▸ new.child_seen
  outside := forall_entries_record h.outside fun _ asked new mem => (asked ▸ safe).child_is_new new (by simp [mem])
  tossed c tossed := mem_entries_record.2 (tossed.imp (h.tossed c) fun ⟨asked, new, _⟩ => ⟨asked, new⟩)
  distinct c entry d entry' same := by
    rw [mem_entries_record] at entry entry'
    obtain old | ⟨asked, new⟩ := entry <;> obtain old' | ⟨asked', new'⟩ := entry'
    · exact h.distinct c old d old' same
    · exact absurd (by simp [← same, h.seen c old]) ((asked' ▸ safe).child_is_new new')
    · exact absurd (by simp [same, h.seen d old']) ((asked ▸ safe).child_is_new new)
    · exact Sum.inl.inj (asked.symm.trans asked')

/-- A safe query keeps the entries apart. -/
protected theorem Apart.record (apart : Apart b y y' D D') (safe : Safe b y y' D' (D, q)) :
    Apart b y y' (record b y D q) D' where
  own := apart.own.record safe
  other := apart.other
  cells := forall_entries_record apart.cells fun c asked new other =>
    safe.noIntersection (.inr ⟨c, asked, inl_mem_items.2 other, new.unpublished⟩)
  labels := forall_entries_record apart.labels fun _ asked new d other same =>
    (asked ▸ safe).child_is_new new (by simp [same, apart.other.seen d other])

protected theorem Apart.idealRun (apart : Apart b y y' D D') (safe : ∀ e ∈ trace b y p D, Safe b y y' D' e) :
    Apart b y y' (idealRun b y p D).2 D' := by
  induction p generalizing D with
  | ret => exact apart
  | ask q k ih =>
    obtain ⟨first, later⟩ := List.forall_mem_cons.1 safe
    exact ih _ (apart.record first) later

/-! ## One configuration for both -/

/-- The configuration `x` serves for one party. -/
structure Matches (x : W.Config) (R : W.Cell → Prop) (γ : ℕ) (y : W.Config) (D : Notes W) : Prop where
  /-- It has the values that the party read from its tape. -/
  reads : ∀ j, Reads D j → x j = y j
  /-- `R` contains the party's truncated entries. -/
  truncated : ∀ c ∈ D.entries, ¬D.tossed c → R c
  /-- There is no drop: no path through `R` loses more than `γ` bits of height on the way to a label that the party has
  seen. -/
  noDrop : ∀ h ∈ D.seen, ¬FallsFrom (γ + 1) R x h 0

/-- It serves for both parties, and no other node has a label that either has seen or that is in `Z`. -/
structure Merges (U : Finset W.Cell) (Z : Finset W.Label) (x : W.Config) (R : W.Cell → Prop) (γ : ℕ) (y y' : W.Config)
    (D D' : Notes W) : Prop where
  own : Matches x R γ y D
  other : Matches x R γ y' D'
  closed : ∀ c, ¬Fixed U c → Reach ∅ x (W.parent c) → child x c ∈ D.seen ∪ (D'.seen ∪ Z) →
    c ∈ D.entries ∨ c ∈ D'.entries

theorem Merges.symm (merges : Merges U Z x R γ y y' D D') : Merges U Z x R γ y' y D' D :=
  ⟨merges.other, merges.own, fun c free node seen => (merges.closed c free node (by rwa [union_left_comm])).symm⟩

theorem Matches.child_eq (h : Matches x R γ y D) (entry : c ∈ D.entries) : child x c = child y c :=
  child_congr (h.reads (c, false) entry)

theorem Matches.back (h : Matches x R γ y (record b y D q)) : Matches x R γ y D where
  reads j read := h.reads j (reads_record read)
  truncated c entry untossed :=
    h.truncated c (mem_entries_record.2 (.inl entry)) (not_or.2 ⟨untossed, fun ⟨_, new, _⟩ => new.unnoted entry⟩)
  noDrop label seen := h.noDrop label (seen_record seen)

/-- What serves after a safe query served before it. -/
theorem Merges.back (merges : Merges b.U b.Z x R γ y y' (record b y D q) D') (safe : Safe b y y' D' (D, q)) :
    Merges b.U b.Z x R γ y y' D D' where
  own := merges.own.back
  other := merges.other
  closed c free node old := by
    refine (merges.closed c free node (union_subset_union_left (fun _ => seen_record) old)).imp_left fun entry => ?_
    obtain before | ⟨rfl, new⟩ := mem_entries_record.1 entry
    · exact before
    · exact absurd (merges.own.child_eq entry ▸ old) (safe.child_is_new new)

theorem Merges.back_idealRun (merges : Merges b.U b.Z x R γ y y' (idealRun b y p D).2 D')
    (safe : ∀ e ∈ trace b y p D, Safe b y y' D' e) : Merges b.U b.Z x R γ y y' D D' := by
  induction p generalizing D with
  | ret => exact merges
  | ask q k ih =>
    obtain ⟨first, later⟩ := List.forall_mem_cons.1 safe
    exact (ih _ merges later).back first

end WalkingOut.Oracle.Ideal
