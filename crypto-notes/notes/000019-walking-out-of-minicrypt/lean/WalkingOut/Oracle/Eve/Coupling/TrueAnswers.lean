import WalkingOut.Oracle.Eve.Coupling.Beliefs

/-!
# The made-up answers are the true ones (Section 10.5, steps 4 and 5)

This is the argument about heights. A party can be wrong about a label in only one way: it takes for dead a label that
hangs below one that was too high for Eve. Her cut-off then exceeded the present one by at least `γ`. Unless there is a
drop of more than `γ` bits, the label is therefore still above the present cut-off, where it looks dead anyway.
-/

namespace WalkingOut.Oracle.Ideal
open Cryptography Finset Forest
variable {W : Forest} {α : Type} {b : Table W} {x y y' : W.Config} {D D' : Notes W} {q : W.Query} {c : W.Cell}
  {h : W.Label} {p : QueryAlg W.Query W.Answer α} {R : W.Cell → Prop} {θ θ' γ s t : ℕ}

/-- A party whose notes `D` are true asks the safe query `q`, and `x` holds the entries both before and after it. -/
structure CoupledQuery (b : Table W) (x : W.Config) (R : W.Cell → Prop) (θ γ : ℕ) (y y' : W.Config) (D D' : Notes W)
    (q : W.Query) : Prop where
  notes : NotesAreTrue x R (θ + γ) D
  safe : Safe b y y' D' (D, q)
  before : Coupled b x R θ γ y y' D D'
  after : Coupled b x R θ γ y y' (record b y D q) D'

namespace CoupledQuery

/-- **A queried label that the party takes for dead comes from above Eve's earlier cut-off.** It is one of the party's
own entries, or an entry of the other party that Eve has published, or else its height would be in the restriction. -/
theorem fromAbove_of_dead (query : CoupledQuery b x R θ γ y y' D D' q) (dead : ∀ t, ¬Believes b D (subject q) t) :
    FromAbove x R (θ + γ) (subject q) := by
  by_cases! restricted : ∀ c, Reach ∅ x (W.parent c) → child x c = subject q → Fixed b.U c
  · exact fun t path => absurd ⟨t, le_rfl, .inl (query.before.height_from_restriction path restricted)⟩ (dead t)
  obtain ⟨c, node, leads, free⟩ := restricted
  rw [← leads] at dead ⊢
  obtain own | other := query.after.merges.closed c free node (mem_union_left _ (leads ▸ subject_seen))
  · obtain old | ⟨rfl, -⟩ := mem_entries_record.1 own
    · exact (query.notes.entries c old).resolve_left fun ⟨t, noted⟩ => dead t ⟨t, le_rfl, .inr (.inr noted)⟩
    · exact absurd (congrArg W.clock leads) (clock_parent_lt x c).ne'
  · have item : .inr (subject q) ∈ items y' D' :=
      inr_mem_items.2 ⟨c, other, query.before.merges.other.child_eq other ▸ leads⟩
    have published : b.listed (subject q) := by_contra fun hidden => query.safe.noIntersection (.inl ⟨item, hidden⟩)
    exact fromAbove_of_not_heightLe <| (query.before.table.old c other (leads ▸ published)).resolve_left
      fun ⟨t, read⟩ => dead t ⟨t, le_rfl, .inr (.inl read)⟩

/-- **Step (4).** A Height query is answered according to the true height. -/
theorem height_is_true (query : CoupledQuery b x R θ γ y y' D D' (.inr (h, θ'))) (visible : t ≤ θ) :
    Believes b D h t ↔ HeightLe x h t := by
  by_cases! alive : ∃ s, Believes b D h s
  · exact query.before.believes_iff query.notes.exact alive.choose_spec
  · exact iff_of_false (alive t) fun low =>
      query.after.merges.own.noDrop h subject_seen ((query.fromAbove_of_dead alive).drop (low.mono visible))

/-- A Child query is answered with the true child. -/
theorem child_is_true (query : CoupledQuery b x R θ γ y y' D D' (.inl c)) : idealChild b y c = child x c := by
  obtain ⟨table, -, merges⟩ := query.after
  unfold idealChild
  split_ifs with fixed
  · exact (child_congr (table.fix (c, false) fixed)).symm
  cases published : b.cells c with
  | some h => exact table.cells c h published
  | none =>
    refine (merges.own.child_eq (mem_entries_record.2 ?_)).symm
    exact or_iff_not_imp_left.2 fun unnoted => ⟨rfl, fixed, published, unnoted⟩

/-- **Step (5), for one query.** The made-up answer is the true one. -/
theorem answer_is_true (query : CoupledQuery b x R θ γ y y' D D' q) (shallow : CutOff θ q) :
    idealAnswer b y D q = answer x q := by
  obtain c | ⟨h, θ'⟩ := q
  · exact Prod.ext query.child_is_true rfl
  · exact Prod.ext rfl <| funext fun t => propext <| and_congr_right fun le => query.height_is_true (le.trans shallow)

/-- A new entry whose parent is believed to be alive is noted with its true height. -/
theorem noted_iff (query : CoupledQuery b x R θ γ y y' D D' (.inl c)) (new : IsNew b D c)
    (alive : Believes b D (W.parent c) s) :
    IsCorrect y c ∧ Believes b D (W.parent c) (t + W.drop c) ↔ HeightLe x (child y c) t := by
  have own := query.after.merges.own
  have tossed : (record b y D (.inl c)).tossed c := .inr ⟨rfl, new, s, alive⟩
  rw [← own.child_eq new.mem_record, query.after.height_entry_iff new.mem_record,
    query.before.believes_iff query.notes.exact alive, isCorrect_congr (own.reads (c, true) tossed)]

/-- Any other new entry is truncated. It comes from above the earlier cut-off, because its parent does. -/
theorem fromAbove_of_truncated (query : CoupledQuery b x R θ γ y y' D D' (.inl c)) (new : IsNew b D c)
    (dead : ∀ t, ¬Believes b D (W.parent c) t) : FromAbove x R (θ + γ) (child x c) := by
  have truncated : R c := query.after.merges.own.truncated c new.mem_record <| not_or.2
    ⟨fun tossed => new.unnoted (query.before.apart.own.tossed c tossed), fun ⟨_, _, t, alive⟩ => dead t alive⟩
  intro t path
  obtain ⟨correct, above⟩ := (query.after.height_entry_iff new.mem_record).1 path
  exact .step truncated (query.fromAbove_of_dead dead _ above) correct

/-- So the notes are still true after the query. -/
theorem notes_after (query : CoupledQuery b x R θ γ y y' D D' q) : NotesAreTrue x R (θ + γ) (record b y D q) where
  exact := by
    refine query.notes.exact.or ⟨?_, ?_⟩
    · rintro _ t ⟨c, rfl, new, rfl, correct, alive⟩
      exact (query.noted_iff new alive).1 ⟨correct, alive⟩
    · rintro _ _ t ⟨c, rfl, new, rfl, -, alive⟩ path
      exact ⟨t, le_rfl, c, rfl, new, rfl, (query.noted_iff new alive).2 path⟩
  entries := by
    refine forall_entries_record (fun c old => (query.notes.entries c old).imp_left (Exists.imp fun _ => .inl)) ?_
    rintro c rfl new
    by_cases! alive : ∃ s, Believes b D (W.parent c) s
    · rw [query.after.merges.own.child_eq new.mem_record]
      exact or_iff_not_imp_left.2 fun unnoted t path =>
        absurd ⟨t, .inr ⟨c, rfl, new, rfl, (query.noted_iff new alive.choose_spec).2 path⟩⟩ unnoted
    · exact .inr (query.fromAbove_of_truncated new alive)

end CoupledQuery

/-- **Steps (4) and (5).** A run of safe queries has the output that it would have with the true oracle. Its notes stay
true, and the run with the true oracle makes no intersection query either. -/
theorem idealRun_is_real (table : TableIsTrue b x θ (θ + γ) D') (notes : NotesAreTrue x R (θ + γ) D)
    (apart : Apart b y y' D D') (shallow : p.Within (CutOff θ))
    (merges : Merges b.U b.Z x R γ y y' (idealRun b y p D).2 D') (safe : ∀ e ∈ trace b y p D, Safe b y y' D' e) :
    (idealRun b y p D).1 = p.run (answer x) ∧ NotesAreTrue x R (θ + γ) (idealRun b y p D).2 ∧
      ∀ q ∈ p.asked (answer x), ¬Intersects b (items y' D') q := by
  induction p generalizing D with
  | ret => exact ⟨rfl, notes, nofun⟩
  | ask q k ih =>
    obtain ⟨first, later⟩ := List.forall_mem_cons.1 safe
    have next := Merges.back_idealRun (p := k (idealAnswer b y D q)) merges later
    have query : CoupledQuery b x R θ γ y y' D D' q :=
      ⟨notes, first, ⟨table, apart, next.back first⟩, ⟨table, apart.record first, next⟩⟩
    obtain ⟨output, true_notes, queries⟩ := ih _ query.notes_after query.after.apart (shallow.2 _) merges later
    rw [QueryAlg.run_ask, QueryAlg.asked_ask, ← query.answer_is_true shallow.1]
    exact ⟨output, true_notes, List.forall_mem_cons.2 ⟨first.noIntersection, queries⟩⟩

end WalkingOut.Oracle.Ideal
