import WalkingOut.Oracle.Forest.Heights

/-!
# Making up the oracle's answers (Section 10.5, "Answers")

The ideal experiment has no shared oracle. Each party has a private configuration `y`, which serves as its tape of fresh
values, and keeps notes of the entries that it has made. It answers a query from the public table if it can, then from
its notes, and otherwise from its tape. A label of which it knows no height counts as dead.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Cryptography Finset Forest
open scoped Classical
variable {W : Forest} {α : Type}

/-! ## Notes and the public table -/

/-- A party's notes, the paper's list `D_S`. -/
@[ext] structure Notes (W : Forest) : Type where
  /-- The cells whose children it took from its tape. -/
  entries : Finset W.Cell
  /-- Those whose correctness bits it took as well. The others are *truncated*: their parents counted as dead. -/
  tossed : W.Cell → Prop
  /-- The bounds on heights that it has derived. -/
  heights : W.Label → ℕ → Prop
  /-- The labels that it has queried or received. -/
  seen : Finset W.Label

/-- The public table. -/
structure Table (W : Forest) : Type where
  /-- The cells of the restriction that Eve has as advice. -/
  U : Finset W.Cell
  /-- Their values, and those of the small tables. -/
  x₀ : W.Config
  /-- The cells that she has published, with their children. -/
  cells : W.Cell → Option W.Label
  /-- The labels that she has published. -/
  listed : W.Label → Prop
  /-- The bounds on heights that she has read. -/
  heights : W.Label → ℕ → Prop

/-- An item is a cell or a label. -/
abbrev Item (W : Forest) : Type := W.Cell ⊕ W.Label

/-- The item has been published. -/
def Table.Has (b : Table W) : Item W → Prop
  | .inl c => b.cells c ≠ none
  | .inr h => b.listed h

/-- The labels of the restriction. -/
def Table.Z (b : Table W) : Finset W.Label := endpoints b.U b.x₀

theorem card_Z (b : Table W) : #b.Z ≤ 2 * #b.U := card_endpoints_le ..

/-- The items of a party's notes: its entries and their children. -/
def items (y : W.Config) (D : Notes W) : Finset (Item W) := D.entries.disjSum (D.entries.image (child y))

/-- The places of its tape that the party has read. -/
def Reads (D : Notes W) : W.Cell × Bool → Prop
  | (c, false) => c ∈ D.entries
  | (c, true) => D.tossed c

/-! ## Answers -/

/-- The party can tell, from the restriction, the table or its notes, that `h` has height at most `t`. The least such
`t` is the paper's `base(h)`. -/
def Believes (b : Table W) (D : Notes W) (h : W.Label) (t : ℕ) : Prop :=
  ∃ s ≤ t, HeightVia W.root (Fixed b.U) b.x₀ h s ∨ b.heights h s ∨ D.heights h s

/-- The cell is not in the restriction, the table or the notes. -/
structure IsNew (b : Table W) (D : Notes W) (c : W.Cell) : Prop where
  free : ¬Fixed b.U c
  unpublished : b.cells c = none
  unnoted : c ∉ D.entries

/-- The child of a cell, as the party sees it. -/
def idealChild (b : Table W) (y : W.Config) (c : W.Cell) : W.Label :=
  if Fixed b.U c then child b.x₀ c else (b.cells c).getD (child y c)

/-- Its answer to a query. -/
def idealAnswer (b : Table W) (y : W.Config) (D : Notes W) : W.Query → W.Answer
  | .inl c => (idealChild b y c, fun _ => False)
  | .inr (h, θ) => (h, fun t => t ≤ θ ∧ Believes b D h t)

/-- Its notes after the query. A new cell becomes an entry, and its correctness bit is read unless its parent counts as
dead. -/
def record (b : Table W) (y : W.Config) (D : Notes W) (q : W.Query) : Notes W where
  entries := {c | c ∈ D.entries ∨ q = .inl c ∧ IsNew b D c}
  tossed c := D.tossed c ∨ q = .inl c ∧ IsNew b D c ∧ ∃ t, Believes b D (W.parent c) t
  heights h t := D.heights h t ∨
    ∃ c, q = .inl c ∧ IsNew b D c ∧ h = child y c ∧ IsCorrect y c ∧ Believes b D (W.parent c) (t + W.drop c)
  seen := insert (subject q) (insert (idealAnswer b y D q).1 D.seen)

/-- The output of an algorithm whose queries are answered in this way, and the notes at its end. -/
def idealRun (b : Table W) (y : W.Config) : QueryAlg W.Query W.Answer α → Notes W → α × Notes W
  | .ret a, D => (a, D)
  | .ask q k, D => idealRun b y (k (idealAnswer b y D q)) (record b y D q)

/-- The queries of that run, each with the notes before it. -/
def trace (b : Table W) (y : W.Config) : QueryAlg W.Query W.Answer α → Notes W → List (Notes W × W.Query)
  | .ret _, _ => []
  | .ask q k, D => (D, q) :: trace b y (k (idealAnswer b y D q)) (record b y D q)

/-- An *intersection query*: its label or cell is unpublished, and is among the items `I` of the other party. -/
def Intersects (b : Table W) (I : Finset (Item W)) (q : W.Query) : Prop :=
  (.inr (subject q) ∈ I ∧ ¬b.listed (subject q)) ∨ ∃ c, q = .inl c ∧ .inl c ∈ I ∧ b.cells c = none

/-- The query `e.2`, asked with the notes `e.1`, creates a label that the party has seen before, or that is in `Z`. -/
def Clash (b : Table W) (y : W.Config) (Z : Finset W.Label) (e : Notes W × W.Query) : Prop :=
  ∃ c, e.2 = .inl c ∧ IsNew b e.1 c ∧ child y c ∈ e.1.seen ∪ Z

/-! ## The effect of one query -/

variable {b : Table W} {y y' : W.Config} {D : Notes W} {q : W.Query} {c : W.Cell} {h : W.Label}

@[simp] theorem inl_mem_items : .inl c ∈ items y D ↔ c ∈ D.entries := by simp [items]

@[simp] theorem inr_mem_items : .inr h ∈ items y D ↔ ∃ c ∈ D.entries, child y c = h := by simp [items]

theorem idealChild_new (new : IsNew b D c) : idealChild b y c = child y c := by
  simp [idealChild, new.free, new.unpublished]

@[simp] theorem mem_entries_record : c ∈ (record b y D q).entries ↔ c ∈ D.entries ∨ q = .inl c ∧ IsNew b D c :=
  mem_filter_univ c

theorem IsNew.mem_record (new : IsNew b D c) : c ∈ (record b y D (.inl c)).entries :=
  mem_entries_record.2 (.inr ⟨rfl, new⟩)

theorem seen_record (seen : h ∈ D.seen) : h ∈ (record b y D q).seen := mem_insert_of_mem (mem_insert_of_mem seen)

theorem subject_seen : subject q ∈ (record b y D q).seen := mem_insert_self ..

theorem IsNew.child_seen (new : IsNew b D c) : child y c ∈ (record b y D (.inl c)).seen := by
  simp [record, idealAnswer, idealChild_new new]

theorem card_seen_record : #(record b y D q).seen ≤ #D.seen + 2 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))

theorem reads_record : ∀ {j : W.Cell × Bool}, Reads D j → Reads (record b y D q) j
  | (_, false), entry => mem_entries_record.2 (.inl entry)
  | (_, true), tossed => .inl tossed

/-- An answer depends only on the places of the tape that the new notes mention. -/
theorem idealAnswer_congr (same : ∀ j, Reads (record b y D q) j → y' j = y j) :
    idealAnswer b y' D q = idealAnswer b y D q := by
  obtain c | _ := q
  · by_cases fixed : Fixed b.U c
    · simp [idealAnswer, idealChild, fixed]
    cases published : b.cells c with
    | some => simp [idealAnswer, idealChild, published]
    | none =>
      have entry : c ∈ (record b y D (.inl c)).entries :=
        mem_entries_record.2 (or_iff_not_imp_left.2 fun unnoted => ⟨rfl, fixed, published, unnoted⟩)
      simp only [idealAnswer, idealChild, child_congr (same (c, false) entry)]
  · rfl

/-- So do the new notes themselves. -/
theorem record_congr (same : ∀ j, Reads (record b y D q) j → y' j = y j) : record b y' D q = record b y D q := by
  refine Notes.ext rfl rfl ?_ (by simp only [record, idealAnswer_congr same])
  ext h t
  refine or_congr_right (exists_congr fun c => and_congr_right fun asked => and_congr_right fun new => ?_)
  rw [child_congr (same (c, false) (mem_entries_record.2 (.inr ⟨asked, new⟩)))]
  exact and_congr_right' (and_congr_left fun alive => isCorrect_congr (same (c, true) (.inr ⟨asked, new, _, alive⟩)))

end WalkingOut.Oracle.Ideal
