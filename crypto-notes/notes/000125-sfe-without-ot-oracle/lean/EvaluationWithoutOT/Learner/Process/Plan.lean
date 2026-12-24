import EvaluationWithoutOT.Learner.Process.Heavy
import EvaluationWithoutOT.Learner.Process.Scale

/-!
# Eve's plan

After each move Eve marks heavy items, the fine ones first, so that the next move starts at a stage where nothing is
heavy. The thresholds are `n⁻¹⁷` for fine items and `n⁻⁴` for coarse ones.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs V Msg : Type} {E : Setting Addr Req Ans Obs} {D : Dialogue (Query Req) (Answer Ans) V Msg}
  {X : Stage Addr Req Ans Obs V Msg} {i m n : ℕ}

/-! ## Marking until nothing is heavy -/

theorem Eligible.not_names {x : Item} (h : Eligible E E.fine x) (pk : PublicKey) : ¬x.Names pk := by
  rcases h.kind with rfl | ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩⟩ <;> exact id

/-- Eve marks the heavy fine items, at no risk. -/
theorem settle_fine (scale : Scale E n) (valid : Valid E X i m) :
    ∃ X', Leads E D i X X' (n ^ 18) 0 ∧ NothingHeavy E D X' E.fine (tiny n 17) := by
  obtain ⟨X', leads, -, light⟩ := exists_nothingHeavy (D := D) (P := fun _ => True) (k := 1) valid modest_fine
    (scale.enough 17) le_rfl trivial fun X valid _ item eligible =>
      ⟨mark E X fun σ => ⟨item σ, fun _ => alice⟩,
        .single (fun σ => (eligible σ).small)
          ((failure_mark_fine valid fun σ => (eligible σ).not_names).trans (add_zero _).ge),
        trivial, fun _ => ⟨_, List.mem_cons_self, rfl⟩⟩
  exact ⟨X', leads.mono (Nat.mul_one _).le (mul_zero _).le, light⟩

/-- When no fine item is heavy, the views are nearly independent, so Eve can mark any item at a small risk. Afterwards
she marks the fine items that have become heavy. -/
theorem mark_and_settle (scale : Scale E n) (valid : Valid E X i m) (room : E.Room m)
    (fine : NothingHeavy E D X E.fine (tiny n 17)) {item : Record Msg Obs → Item}
    (small : ∀ σ, (item σ).Small E.s E.t) :
    ∃ X', Leads E D i X X' (1 + n ^ 18) (3 * tiny n 8) ∧ NothingHeavy E D X' E.fine (tiny n 17) ∧
      ∀ ω, Marked (X' ω).σ.marks (item (X ω).σ) := by
  obtain ⟨owner, risk⟩ := failure_mark valid room (valid.independent fine) (tiny_nonneg n 8) scale.root small
  have marked := Leads.single (rule := fun σ => ⟨item σ, owner σ⟩) small risk
  obtain ⟨X', settled, fine⟩ := settle_fine (D := D) scale (marked.valid valid)
  exact ⟨X', (marked.trans settled).mono le_rfl (by linarith [scale.luck_le 8 (by omega)]), fine,
    fun ω => marked_mono (settled.later ω) ⟨_, List.mem_cons_self, rfl⟩⟩

/-- In this way she marks the heavy coarse items as well. -/
theorem settle (scale : Scale E n) (valid : Valid E X i m) (room : E.Room (m + n ^ 24)) :
    ∃ X', Leads E D i X X' (n ^ 24) (3 * tiny n 3) ∧ NothingHeavy E D X' E.fine (tiny n 17) ∧
      NothingHeavy E D X' E.coarse (tiny n 4) := by
  obtain ⟨X', first, fine⟩ := settle_fine (D := D) scale valid
  have room : E.Room (m + n ^ 18 + n ^ 5 * (1 + n ^ 18)) :=
    room.mono ((Nat.add_assoc ..).trans_le (Nat.add_le_add_left scale.marks_le m))
  obtain ⟨X'', rest, light⟩ := exists_nothingHeavy (P := (NothingHeavy E D · E.fine (tiny n 17))) (first.valid valid)
    modest_coarse (scale.enough 4) (mul_nonneg zero_le_three (tiny_nonneg n 8)) fine
    fun _ valid fine _ eligible => mark_and_settle scale valid room fine fun σ => (eligible σ).small
  have pos := scale.pos
  exact ⟨X'', (first.trans rest).mono scale.marks_le (le_of_eq (by unfold tiny; push_cast; field_simp; ring)), light⟩

/-! ## Moves and marking in turn -/

variable (E D n i X) in
/-- The stage after `i` moves: nothing is heavy, and the process has probably not failed. -/
structure Regular : Prop where
  valid : Valid E X i (i * n ^ 24)
  fine : NothingHeavy E D X E.fine (tiny n 17)
  coarse : NothingHeavy E D X E.coarse (tiny n 4)
  safe : failure E D X i ≤ (8 * i + 1) * tiny n 3

theorem regular_start (scale : Scale E n) : Regular E D (start E) 0 n where
  valid := valid_start.mono (Nat.zero_le _)
  fine _ _ := by simpa [stateLaw, summary, hidden, start, fine] using tiny_nonneg n 17
  coarse _ _ := by simpa [stateLaw, summary, hidden, start, coarse] using tiny_nonneg n 4
  safe := failure_start.trans (by simpa using scale.luck_le 3 (by omega))

namespace Regular

theorem independent (h : Regular E D X i n) (scale : Scale E n) : Independent E D X (tiny n 3) := fun F =>
  (h.valid.independent h.fine F).trans <| le_trans (le_of_eq (by push_cast; ring))
    (scale.mul_tiny_le (2 * E.N) 17 3 (by have := scale.items; omega) (by omega))

theorem safe_move (h : Regular E D X i n) (scale : Scale E n) (le : i ≤ E.t) (allowed : ∀ l v, E.Allowed (D.ask l v)) :
    failure E D (move E D (D.mover i) X) (i + 1) ≤ (8 * i + 6) * tiny n 3 := by
  have linear := scale.linear
  have few : E.perQuery ≤ n := by unfold perQuery; omega
  have step := failure_move h.valid (scale.room (Scale.mul_pow_le (by omega) 24)) allowed (h.independent scale) h.fine
    h.coarse
  linarith [h.safe, scale.luck_le 3 (by omega), scale.mul_tiny_le _ 17 3 few (by omega),
    scale.mul_tiny_le _ 4 3 few (by omega)]

/-- After the next move, Eve can mark so as to reach a regular stage again. -/
theorem next (h : Regular E D X i n) (scale : Scale E n) (le : i ≤ E.t) (allowed : ∀ l v, E.Allowed (D.ask l v)) :
    ∃ X' rules, Marking E (move E D (D.mover i) X) X' (n ^ 24) rules ∧ Regular E D X' (i + 1) n := by
  have valid := h.valid.move le allowed (D.mover i)
  have room : E.Room ((i + 1) * n ^ 24) := scale.room (Scale.mul_pow_le (by have := scale.linear; omega) 24)
  obtain ⟨X', leads, fine, coarse⟩ := settle (D := D) scale valid (room.mono (Nat.succ_mul ..).ge)
  obtain ⟨rules, marking⟩ := leads.marking
  exact ⟨X', rules, marking, (leads.valid valid).mono (Nat.succ_mul ..).ge, fine, coarse,
    by push_cast; linarith [h.safe_move scale le allowed, leads.risk]⟩

end Regular

variable (E X i) in
/-- At the stage `X` there are `i` messages, and Eve's record is the one that the plan makes from them. -/
structure Planned (plan : Plan Msg Obs) : Prop where
  length : ∀ ω, (X ω).σ.messages.length = i
  record : ∀ ω, record plan (E.see ω.1) (X ω).σ.messages = (X ω).σ

theorem Planned.next {plan : Plan Msg Obs} (h : Planned E X i plan) {p : Party} {X' : Stage Addr Req Ans Obs V Msg}
    (marking : Marking E (move E D p X) X' m (plan i)) : Planned E X' (i + 1) plan where
  length ω := by simp [marking.apply, messages_foldl, move, h.length]
  record ω := by simp only [marking.apply, messages_foldl, move, record_concat, h.record, Record.hear, h.length]

/-- **There is a plan** with which every move starts at a regular stage. -/
theorem exists_plan (scale : Scale E n) (allowed : ∀ l v, E.Allowed (D.ask l v)) :
    ∃ plan : Plan Msg Obs, plan.Bounded E.s E.t (n ^ 24) ∧ ∀ i ≤ E.t, ∃ X, Regular E D X i n ∧ Planned E X i plan := by
  have next (i X) : ∃ X' rules, Marking E (move E D (D.mover i) X) X' (n ^ 24) rules ∧
      (i ≤ E.t ∧ Regular E D X i n → Regular E D X' (i + 1) n) := by
    by_cases h : i ≤ E.t ∧ Regular E D X i n
    · obtain ⟨X', rules, marking, regular⟩ := h.2.next scale h.1 allowed
      exact ⟨X', rules, marking, fun _ => regular⟩
    · exact ⟨_, [], ⟨Nat.zero_le _, by simp, rfl⟩, (absurd · h)⟩
  choose after rules marking regular using next
  let X (i : ℕ) : Stage Addr Req Ans Obs V Msg := Nat.rec (start E) after i
  refine ⟨fun i => rules i (X i), fun i => ⟨(marking ..).few, (marking ..).small⟩, fun i le => ⟨X i, ?_⟩⟩
  induction i with
  | zero => exact ⟨regular_start scale, fun _ => rfl, fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨h, planned⟩ := ih (Nat.le_of_succ_le le)
    exact ⟨regular i _ ⟨Nat.le_of_succ_le le, h⟩, planned.next (marking i (X i))⟩

end EvaluationWithoutOT.Process
