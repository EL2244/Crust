import EvaluationWithoutOT.Learner.Marks

/-! # Eve's record grows, and is made of few sights -/

namespace EvaluationWithoutOT

variable {Obs Msg : Type} {plan : Plan Msg Obs} {see see' : List Mark → Sight Obs} {σ : Record Msg Obs}
  {rules : List (Record Msg Obs → Mark)} {s t t' n n' : ℕ}

/-- Following some rules adds a mark and a sight for each. -/
theorem foldl_mark (see : List Mark → Sight Obs) (rules : List (Record Msg Obs → Mark)) (σ : Record Msg Obs) :
    ∃ marks sights, rules.foldl (Record.mark see) σ = ⟨σ.messages, marks ++ σ.marks, sights ++ σ.sights⟩ ∧
      marks.length = rules.length ∧ sights.length = rules.length := by
  induction rules using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, rfl, rfl⟩
  | append_singleton rules rule ih =>
    obtain ⟨marks, sights, e, lengths⟩ := ih
    rw [List.foldl_append, e]
    exact ⟨_ :: marks, _ :: sights, rfl, by simp [lengths]⟩

theorem record_concat (l : List Msg) (m : Msg) : record plan see (l ++ [m]) = (record plan see l).hear plan see m :=
  List.foldl_append

theorem messages_foldl : (rules.foldl (Record.mark see) σ).messages = σ.messages := by
  obtain ⟨_, _, e, -⟩ := foldl_mark see rules σ
  rw [e]

theorem record_messages (plan : Plan Msg Obs) (see : List Mark → Sight Obs) (l : List Msg) :
    (record plan see l).messages = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l m ih => rw [record_concat, Record.hear, messages_foldl, ih]

theorem record_step (plan : Plan Msg Obs) (see : List Mark → Sight Obs) (l : List Msg) (m : Msg) :
    record plan see (l ++ [m]) =
      (plan l.length).foldl (Record.mark see) ⟨l ++ [m], (record plan see l).marks, (record plan see l).sights⟩ := by
  rw [record_concat, Record.hear, record_messages]

theorem marks_suffix_foldl (see : List Mark → Sight Obs) (rules : List (Record Msg Obs → Mark)) (σ : Record Msg Obs) :
    σ.marks <:+ (rules.foldl (Record.mark see) σ).marks := by
  obtain ⟨_, _, e, -⟩ := foldl_mark see rules σ
  rw [e]
  exact List.suffix_append ..

theorem foldl_mark_congr (h : ∀ M, M <:+ (rules.foldl (Record.mark see) σ).marks → see' M = see M) :
    rules.foldl (Record.mark see') σ = rules.foldl (Record.mark see) σ := by
  induction rules generalizing σ with
  | nil => rfl
  | cons rule rules ih =>
    rw [List.foldl_cons, Record.mark, h (rule σ :: σ.marks) (marks_suffix_foldl see rules (σ.mark see rule))]
    exact ih h

/-- The record depends only on the sights that are in it. -/
theorem record_congr {l : List Msg} (h : ∀ M, M <:+ (record plan see l).marks → see' M = see M) :
    record plan see' l = record plan see l := by
  induction l using List.reverseRecOn with
  | nil => simp [record, h [] List.nil_suffix]
  | append_singleton l m ih =>
    rw [record_step] at h
    have grows := marks_suffix_foldl see (plan l.length)
      ⟨l ++ [m], (record plan see l).marks, (record plan see l).sights⟩
    rw [record_step, record_step, ih fun M early => h M (early.trans grows)]
    exact foldl_mark_congr h

/-- **The record grows:** it determines its earlier values. -/
theorem exists_earlier (plan : Plan Msg Obs) : ∃ earlier : ℕ → Record Msg Obs → Record Msg Obs,
    ∀ see l i, earlier i (record plan see l) = record plan see (l.take i) := by
  let undo (σ : Record Msg Obs) : Record Msg Obs :=
    let k := (plan (σ.messages.length - 1)).length
    ⟨σ.messages.dropLast, σ.marks.drop k, σ.sights.drop k⟩
  have undoes (see l m) : undo (record plan see (l ++ [m])) = record plan see l := by
    obtain ⟨_, _, e, marks, sights⟩ :=
      foldl_mark see (plan l.length) ⟨l ++ [m], (record plan see l).marks, (record plan see l).sights⟩
    rw [record_step, e]
    refine Eq.trans ?_ (congrArg (Record.mk · (record plan see l).marks (record plan see l).sights)
      (record_messages plan see l).symm)
    simp [undo, List.drop_left' marks, List.drop_left' sights]
  refine ⟨fun i σ => undo^[σ.messages.length - i] σ, fun see l i => ?_⟩
  simp only [record_messages]
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l m ih =>
    rcases le_or_gt i l.length with le | gt
    · rw [show (l ++ [m]).length - i = l.length - i + 1 by simp; omega, Function.iterate_succ_apply,
        List.take_append_of_le_length le, undoes, ih]
    · rw [Nat.sub_eq_zero_of_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      rfl

/-! ## A bounded plan -/

theorem Plan.Bounded.mono (h : plan.Bounded s t n) (words : t ≤ t') (marks : n ≤ n') : plan.Bounded s t' n' :=
  fun i => ⟨(h i).1.trans marks, fun rule mem σ => ((h i).2 rule mem σ).mono words⟩

/-- There are at most `n` marks, and they are small. -/
abbrev SmallMarks (s t n : ℕ) (M : List Mark) : Prop := M.length ≤ n ∧ ∀ m ∈ M, m.item.Small s t

theorem SmallMarks.mono {M : List Mark} (h : SmallMarks s t n M) (le : n ≤ n') : SmallMarks s t n' M :=
  ⟨h.1.trans le, h.2⟩

theorem SmallMarks.cons {M : List Mark} {m : Mark} (h : SmallMarks s t n M) (small : m.item.Small s t) :
    SmallMarks s t (n + 1) (m :: M) :=
  ⟨Nat.succ_le_succ h.1, List.forall_mem_cons.2 ⟨small, h.2⟩⟩

theorem SmallMarks.foldl (h : SmallMarks s t n σ.marks) (small : ∀ rule ∈ rules, ∀ σ, (rule σ).item.Small s t)
    (le : n + rules.length ≤ n') : SmallMarks s t n' (rules.foldl (Record.mark see) σ).marks := by
  induction rules generalizing σ n with
  | nil => exact h.mono le
  | cons rule rules ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 small
    exact ih (σ := σ.mark see rule) (h.cons (first σ)) rest (by rw [List.length_cons] at le; omega)

theorem SmallMarks.queryable (h : SmallMarks s t n σ.marks) (small : ∀ rule ∈ rules, ∀ σ, (rule σ).item.Small s t)
    (le : n + rules.length ≤ n') :
    Queryable {M | SmallMarks s t n' M} rules.length fun see => rules.foldl (Record.mark see) σ := by
  induction rules generalizing σ n with
  | nil => exact .const σ
  | cons rule rules ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 small
    rw [List.length_cons] at le
    have look : Queryable {M | SmallMarks s t n' M} 1 fun see : List Mark → Sight Obs => see (rule σ :: σ.marks) :=
      .query ((h.cons (first σ)).mono (n' := n') (by omega))
    exact (look.bind fun sight => ih (σ := ⟨σ.messages, rule σ :: σ.marks, sight :: σ.sights⟩) (h.cons (first σ)) rest
      (by omega)).of_le (Nat.add_comm ..).le

theorem Plan.Bounded.marks (h : plan.Bounded s t n) (see : List Mark → Sight Obs) (l : List Msg) :
    SmallMarks s t (l.length * n) (record plan see l).marks := by
  induction l using List.reverseRecOn with
  | nil => simp [SmallMarks, record]
  | append_singleton l m ih =>
    obtain ⟨few, small⟩ := h l.length
    rw [record_step]
    exact SmallMarks.foldl ih small (by simpa [Nat.succ_mul] using few)

/-- As a function of `see`, the record is computed with one query for each mark. -/
theorem Plan.Bounded.queryable (h : plan.Bounded s t n) (l : List Msg) :
    Queryable {M | SmallMarks s t (l.length * n) M} (l.length * n + 1) fun see => record plan see l := by
  have : Nonempty (Record Msg Obs) := ⟨⟨[], [], []⟩⟩
  induction l using List.reverseRecOn with
  | nil => exact ((Queryable.query (q := []) (by simp [SmallMarks])).map fun x => Record.mk [] [] [x]).of_le (by simp)
  | append_singleton l m ih =>
    obtain ⟨few, small⟩ := h l.length
    have before := ih.mono (ok' := {M | SmallMarks s t (l.length * n + n) M})
      (fun _ hM => SmallMarks.mono hM (Nat.le_add_right ..)) le_rfl
    have after := before.andThen
      (g := fun σ see => (plan l.length).foldl (Record.mark see) ⟨l ++ [m], σ.marks, σ.sights⟩)
      fun see => SmallMarks.queryable (σ := ⟨l ++ [m], (record plan see l).marks, (record plan see l).sights⟩)
        (h.marks see l) small (Nat.add_le_add_left few _)
    rw [List.length_append, List.length_singleton, Nat.succ_mul]
    exact (after.congr fun see => (record_step ..).symm).of_le (by omega)

end EvaluationWithoutOT
