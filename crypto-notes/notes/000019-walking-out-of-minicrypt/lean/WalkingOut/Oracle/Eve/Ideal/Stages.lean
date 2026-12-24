import WalkingOut.Oracle.Eve.Ideal.GivenTheView

/-!
# Eve's stages are complete (Section 10.5, step 2)

A party has few unpublished items, since only its own turns add to them. While one is heavy, each probe publishes one of
them with probability at least `ε`. So after many probes it is unlikely that a heavy item remains.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Finset Forest
open scoped Classical
variable {W : Forest} {Cn M : Type} {b : Table W} {i : Item W} {r : Result W M} {s : View W Cn M} {S : Bool}
  {v : Cn × W.Config}

theorem Table.Has.publish (has : b.Has i) : (b.publish r).Has i := by
  cases r <;> cases i <;> simp_all [Table.publish, Table.Has, ite_eq_iff]

theorem View.mem_unpublished : i ∈ s.unpublished S v ↔ i ∈ items v.2 (s.notes S v) ∧ ¬s.table.Has i := mem_filter

/-- A Height query creates no item. -/
theorem items_record_height {y : W.Config} {D : Notes W} (q : W.Label × ℕ) :
    items y (record b y D (.inr q)) = items y D := by
  ext (_ | _) <;> simp

/-- A probe publishes its item, and every item that it creates. -/
theorem probe_publishes {y : W.Config} {D : Notes W} {θ : ℕ} {item : Option (Item W)}
    (held : i ∈ items y (idealRun b y (probe M θ item) D).2)
    (hidden : ¬(b.publish (idealRun b y (probe M θ item) D).1).Has i) : i ∈ items y D ∧ item ≠ some i := by
  obtain _ | c | h := item
  · exact ⟨held, nofun⟩
  · have not_the_cell : .inl c ≠ i := by rintro rfl; simp [probe, idealRun, Table.publish, Table.Has] at hidden
    have not_its_child : .inr (idealChild b y c) ≠ i := by rintro rfl; exact hidden (.inr rfl)
    refine ⟨?_, by simpa using not_the_cell⟩
    simp only [probe, idealRun, items_record_height] at held
    cases i <;> simp only [inl_mem_items, inr_mem_items, mem_entries_record] at held ⊢ <;> grind [idealChild_new]
  · exact ⟨items_record_height (h, θ) ▸ held, by rintro ⟨⟩; exact hidden (.inr rfl)⟩

namespace Attack
variable {T : Attack W Cn M} {e j n : ℕ} {ω : Bool → Cn × W.Config} {δ : ℝ}

@[simp] theorem unpublished_start : T.start.unpublished S v = ∅ := by simp [start, View.unpublished, items]

@[simp] theorem publish_visible : b.publish (T.visible e r) = b.publish r := by cases r <;> rfl

variable [Finite Cn] [Nonempty Cn]

/-! ## Counting the unpublished items -/

theorem unpublished_idle (idle : S ≠ T.speaker e) : (T.observe s e j r).unpublished S v ⊆ s.unpublished S v := by
  intro i mem
  rw [View.mem_unpublished, notes_idle idle] at mem
  exact View.mem_unpublished.2 ⟨mem.1, mt .publish mem.2⟩

/-- A turn of `n` queries adds at most `2n` of them. -/
theorem card_unpublished_turn (few : T.AtMost n) :
    #((T.observe s e 0 r).unpublished S v) ≤ #(s.unpublished S v) + 2 * n := by
  obtain rfl | idle := eq_or_ne S (T.speaker e)
  · obtain ⟨new, short, old_or_new⟩ := items_idealRun (b := s.table) (y := v.2) (D := s.notes (T.speaker e) v)
      (atMost_algorithm (s := s) (e := e) (j := 0) few v.1)
    refine le_trans (card_le_card fun i mem => ?_) ((card_union_le _ new).trans (Nat.add_le_add_left short _))
    rw [View.mem_unpublished, notes_speaker] at mem
    exact mem_union.2 <| (mem_union.1 (old_or_new mem.1)).imp_left fun old =>
      View.mem_unpublished.2 ⟨old, mt .publish mem.2⟩
  · exact (card_le_card (unpublished_idle idle)).trans le_self_add

/-- A probe adds none, and removes the heavy item if the speaker holds it. -/
theorem of_unpublished_probe (mem : i ∈ (T.next s e (j + 1) ω).unpublished (T.speaker e) (ω (T.speaker e))) :
    i ∈ s.unpublished (T.speaker e) (ω (T.speaker e)) ∧ T.heavyItem s e ≠ some i := by
  rw [View.mem_unpublished, notes_speaker] at mem
  obtain ⟨old, other⟩ := probe_publishes mem.1 (publish_visible (T := T) (e := e) ▸ mem.2)
  exact ⟨View.mem_unpublished.2 ⟨old, mt .publish mem.2⟩, other⟩

theorem unpublished_probe : (T.next s e (j + 1) ω).unpublished S (ω S) ⊆ s.unpublished S (ω S) := by
  obtain rfl | idle := eq_or_ne S (T.speaker e)
  exacts [fun _ mem => (of_unpublished_probe mem).1, unpublished_idle idle]

/-- So there are at most `2n` for each turn so far. -/
theorem card_unpublished_le (few : T.AtMost n) : #((T.view ω e j).unpublished S (ω S)) ≤ 2 * n * (e + min j 1) := by
  induction e, j using T.along_steps with
  | start => simp [view_start]
  | epoch e ih => simpa [view_epoch] using ih
  | step e j ih =>
    rw [view_step]
    cases j
    · exact (card_unpublished_turn few).trans (by simpa [mul_add] using ih)
    · exact (card_le_card unpublished_probe).trans (by simpa using ih)

/-! ## One stage -/

variable (T) in
/-- The speaker of epoch `e` has no heavy item left. The paper calls a stage *complete* when it achieves this. -/
def Complete (s : View W Cn M) (e : ℕ) : Prop := s.Light (T.speaker e) (T.ε (e + 1))

/-- Once the stage is complete, a probe does nothing. -/
theorem Complete.next_eq (complete : T.Complete s e) : T.next s e (j + 1) ω = s := by
  have none_left : T.heavyItem s e = none := dite_eq_right (not_exists.2 complete)
  ext1 <;> simp +contextual [observe, idealStep, algorithm, none_left, probe, idealRun, visible, Table.publish,
    Result.output?, funext_iff]

/-- While the stage is not complete, the speaker holds the item that Eve probes with probability at least `ε`. -/
theorem pr_probe_hits (T : Attack W Cn M) (e j : ℕ) :
    T.ε (e + 1) * ((unif _).pr fun ω => ¬T.Complete (T.view ω e j) e) ≤ (unif _).pr fun ω =>
      ∃ i ∈ (T.view ω e j).unpublished (T.speaker e) (ω (T.speaker e)), T.heavyItem (T.view ω e j) e = some i := by
  rw [T.pr_redraw e j (T.speaker e) fun s ω => ∃ i ∈ s.unpublished _ (ω (T.speaker e)), T.heavyItem s e = some i,
    Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun ω => ?_
  generalize T.view ω e j = s
  by_cases complete : T.Complete s e
  · simp [complete, Law.pr_nonneg]
  have heavy : ∃ i, s.Heavy (T.speaker e) (T.ε (e + 1)) i := not_forall_not.1 complete
  rw [ite_eq_left complete, mul_one]
  exact heavy.choose_spec.trans (Law.pr_mono _ fun v held => ⟨heavy.choose, by simpa using held, dite_eq_left heavy⟩)

variable (T) in
/-- The mean number of unpublished items of the speaker of epoch `e`, after its turn and `q` probes. -/
def remaining (e q : ℕ) : ℝ := (unif _).ex fun ω => #((T.view ω e (q + 1)).unpublished (T.speaker e) (ω (T.speaker e)))

/-- So a probe lowers that mean by at least `ε` times the probability that the stage is not yet complete. -/
theorem remaining_succ_le (T : Attack W Cn M) (e q : ℕ) :
    T.remaining e (q + 1) + T.ε (e + 1) * ((unif _).pr fun ω => ¬T.Complete (T.view ω e (q + 1)) e) ≤
      T.remaining e q := by
  grw [T.pr_probe_hits e (q + 1)]
  rw [remaining, Law.pr_eq, ← Law.ex_add]
  refine Law.ex_mono _ fun ω => ?_
  rw [view_step]
  split_ifs with hit
  · obtain ⟨i, held, probed⟩ := hit
    exact_mod_cast card_lt_card ((ssubset_iff_of_subset unpublished_probe).2
      ⟨i, held, fun still => (of_unpublished_probe still).2 probed⟩)
  · exact_mod_cast card_le_card unpublished_probe

/-- The sum over `q` probes. A stage that is not complete after them was not complete before any of them. -/
theorem remaining_le (nonneg : 0 ≤ T.ε (e + 1)) (q : ℕ) :
    T.remaining e q + T.ε (e + 1) * q * ((unif _).pr fun ω => ¬T.Complete (T.view ω e (q + 1)) e) ≤
      T.remaining e 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have earlier : ((unif _).pr fun ω => ¬T.Complete (T.view ω e (q + 1 + 1)) e) ≤
        (unif _).pr fun ω => ¬T.Complete (T.view ω e (q + 1)) e :=
      Law.pr_mono _ fun ω => mt fun complete => by rwa [view_step, complete.next_eq]
    grw [earlier]
    push_cast
    linarith [T.remaining_succ_le e q]

/-- **Step (2), first half.** With enough probes, a stage is complete except with probability `δ`. -/
theorem stages_are_complete (few : T.AtMost n) (nonneg : 0 ≤ T.ε (e + 1))
    (enough : 2 * n * (e + 1) < T.ε (e + 1) * T.probes e * δ) :
    ((unif _).pr fun ω => ¬T.Complete (T.view ω (e + 1) 0) e) ≤ δ := by
  have at_first : T.remaining e 0 ≤ 2 * n * (e + 1) := Law.ex_le_const _ fun ω => mod_cast card_unpublished_le few
  have at_last : 0 ≤ T.remaining e (T.probes e) := Law.const_le_ex _ fun _ => Nat.cast_nonneg _
  simp only [view_epoch]
  exact (lt_of_mul_lt_mul_left (a := T.ε (e + 1) * T.probes e) (by linarith [remaining_le nonneg (T.probes e)])
    (by positivity)).le

end Attack
end WalkingOut.Oracle.Ideal
