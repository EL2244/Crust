import Garbling.Rejecting.Process

/-!
# What is true of every execution

Each public choice is a function of the state, so the process reaches a state exactly when both seeds fit it. A view
depends only on the entries in its list. And only `O(n)` actions are rounds or concern a query that the acting party
holds.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

variable {σ : Setting} (ω : σ.Sample) (t : ℕ) (p : Party)

/-- A private list is true of the table. -/
theorem agrees_view (s : σ.Seed) : Agrees s.2 ((state ω t).view p s).known := by
  induction t with
  | zero => intro x hx; obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; rfl
  | succ t ih =>
    simp only [state, State.next]
    split_ifs
    · exact agrees_append.2 ⟨QueryAlg.agrees_trace _ _, ih⟩
    · exact ih

/-- A party behaves in the same way on every table that agrees with its list. -/
theorem view_local {m : σ.C.Mem} {H H' : Table} (h : Agrees H' ((state ω t).view p (m, H)).known) :
    (state ω t).view p (m, H') = (state ω t).view p (m, H) ∧
      ((state ω t).fits p (m, H) → (state ω t).fits p (m, H')) := by
  induction t with
  | zero =>
    have same (q) (hq : q ∈ smallQueries σ.n) : H' q = H q :=
      h (q, H q) (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
    refine ⟨congrArg (View.mk m) (List.map_congr_left fun q hq => ?_), fun fits q r plain hq => ?_⟩
    · exact congrArg _ (same q (Finset.mem_toList.1 hq))
    · refine (same q ?_).trans (fits q r plain hq)
      by_contra h; simp [smallEntries, h] at hq
  | succ t ih =>
    simp only [state, State.next] at h ⊢
    by_cases acts : p = (state ω t).actor
    · subst acts
      simp only [ite_true, forall_const] at h ⊢
      obtain ⟨new, old⟩ := agrees_append.1 h
      obtain ⟨view, fits⟩ := ih old
      rw [QueryAlg.agrees_trace_iff] at new
      simp only [State.news, Board.reply, Board.perform, view, QueryAlg.run_congr new,
        QueryAlg.trace_congr new, true_and]
      exact And.imp_left fits
    · simpa [acts] using ih (by simpa [acts] using h)

/-- A party that announces a hash or a garbling tells the truth. -/
theorem reply_plain {B : Board σ} {act : Action} {w : View σ} {H : Table} {q : Query} {r : Answer}
    (agrees : Agrees H w.known) (plain : q.IsPlain) (h : B.reply act w H = .entry q r) : H q = r := by
  cases act with
  | learn p q' => cases h; rfl
  | examine p e =>
    simp only [Board.reply, Board.task] at h
    split at h
    · cases h; simp at plain
    · next z hz =>
      obtain ⟨-, r', mem, matched⟩ := of_first_eq_some hz
      split_ifs at h
      · cases h; exact (agrees _ mem).trans matched.answer_eq
      · rw [QueryAlg.run_map] at h; cases h; simp at plain
  | turn => simp [Board.reply, Board.task] at h
  | stop => cases h

theorem trueOf_state : (state ω t).board.pub.TrueOf ω.1 := by
  intro q r plain h
  induction t with
  | zero =>
    change (if _ then _ else _) = _ at h
    split_ifs at h
    exact Option.some.inj h
  | succ t ih =>
    rcases Board.of_post_eq_some h with h | h
    · exact ih h
    · exact reply_plain (agrees_view ω t _ _) plain h

theorem small_published {z : LabeledCircuit} (small : ¬z.shape.Large σ.n) :
    (state ω t).board.pub (.garble z) = some (ω.1 (.garble z)) := by
  induction t with
  | zero => exact ite_eq_left (mem_smallQueries.2 ⟨z, rfl, small⟩)
  | succ t ih => exact Board.post_of_some ih

theorem consistent_state : (state ω t).Consistent p (seedOf ω p) := by
  refine ⟨?_, trueOf_state ω t⟩
  induction t with
  | zero => exact trueOf_state ω 0
  | succ t ih => exact ⟨ih, fun h => by rw [← h]⟩

/-- The executions that reach a state form a rectangle. -/
theorem state_eq_of_fits {ω' : σ.Sample} (h : ∀ p, (state ω t).fits p (seedOf ω' p)) : state ω' t = state ω t := by
  induction t with
  | zero =>
    refine congrArg (State.initial σ) (funext fun q => ?_)
    unfold smallEntries
    split_ifs with small
    · obtain ⟨z, rfl, -⟩ := mem_smallQueries.1 small
      exact congrArg some (h .alice _ _ (Query.isPlain_garble z) (ite_eq_left small))
    · rfl
  | succ t ih => simp only [state, ih fun p => (h p).1, (h _).2 rfl]

/-- A party's credit never exceeds `2n`. -/
theorem credit_view {s : σ.Seed} (h : (state ω t).fits p s) :
    (state ω t).board.credit ((state ω t).view p s) ≤ 2 * σ.n := by
  induction t with
  | zero =>
    have zero : (((state ω 0).view p s).known.map (state ω 0).board.pub.worth).sum = 0 := by
      refine List.sum_eq_zero fun c hc => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      simp [Pub.worth, state, State.initial, smallEntries, Finset.mem_toList.1 hq]
    have := σ.C.budget_le ((state ω 0).view p s).mem
    unfold Board.credit; omega
  | succ t ih =>
    refine le_trans ?_ (ih h.1)
    simp only [state, State.next]
    split_ifs with acts
    · rw [← h.2 acts, acts]
      exact le_trans (Nat.le_add_right _ _) (Board.credit_perform (state ω t).permits_action)
    · exact Board.credit_post_le

/-- The properties of a state of positive probability. -/
structure State.Sound (S : State σ) : Prop where
  agrees : ∀ p s, Agrees s.2 (S.view p s).known
  locality : ∀ p m H H', Agrees H' (S.view p (m, H)).known →
    S.view p (m, H') = S.view p (m, H) ∧ (S.fits p (m, H) → S.fits p (m, H'))
  credit : ∀ p s, S.fits p s → S.board.credit (S.view p s) ≤ 2 * σ.n
  possible : ∀ p, 0 < (σ.seedLaw p).pr (S.Consistent p)

theorem sound_state (h : ω ∈ σ.samples.support) : (state ω t).Sound where
  agrees := agrees_view ω t
  locality p _ _ _ := view_local ω t p
  credit p _ := credit_view ω t p
  possible p :=
    have ⟨table, coins⟩ := Law.mem_support_prod.1 h
    Law.pr_pos_iff.2 ⟨seedOf ω p, Law.mem_support_prod.2 ⟨Law.mem_support_pi.1 coins p, table⟩, consistent_state ω t p⟩

/-- Action number `t` is a round, or concerns a query that the acting party holds. -/
def HitsAt : Prop := (state ω t).board.Hits (viewAt ω t (state ω t).actor) (state ω t).action

/-- **Lemma 6.1.** However long the process runs, at most `5n` actions hit. -/
theorem sum_hits_le (N : ℕ) : ∑ t ∈ Finset.range N, (if HitsAt ω t then 1 else 0) ≤ 5 * σ.n := by
  suffices ∑ t ∈ Finset.range N, (if HitsAt ω t then 1 else 0) +
      (∑ p, (state ω N).board.credit (viewAt ω N p) + (σ.n - (state ω N).board.msgs.length)) ≤ 5 * σ.n by omega
  induction N with
  | zero =>
    have credit (p) : (state ω 0).board.credit (viewAt ω 0 p) ≤ 2 * σ.n := credit_view ω 0 p (consistent_state ω 0 p).1
    have := credit .alice
    have := credit Party.alice.other
    rw [Finset.sum_range_zero, Party.sum_eq .alice]; omega
  | succ t ih =>
    rw [Party.sum_eq (state ω t).actor] at ih
    rw [Finset.sum_range_succ, Party.sum_eq (state ω t).actor, viewAt_succ_actor, viewAt_succ_other, board_succ]
    have permitted := (state ω t).permits_action
    have hits : HitsAt ω t ↔ (state ω t).board.Hits (viewAt ω t (state ω t).actor) (state ω t).action := Iff.rfl
    generalize viewAt ω t (state ω t).actor = a, viewAt ω t (state ω t).actor.other = b, (state ω t).action = act,
      (state ω t).board = B at *
    have actor := Board.credit_perform (w := a) (H := ω.1) permitted
    have other := Board.credit_post_le (B := B) (w := b) (news := B.reply act a ω.1)
    have grows : B.msgs.length ≤ (B.post (B.reply act a ω.1)).msgs.length := by
      cases B.reply act a ω.1 <;> simp [Board.post]
    by_cases turn : act = .turn
    · subst turn
      have : (B.post (B.reply .turn a ω.1)).msgs.length = B.msgs.length + 1 := by
        simp [Board.reply, Board.task, Board.post]
      have : B.msgs.length < σ.n := permitted
      split_ifs <;> omega
    · split_ifs with h
      · rw [ite_eq_left ⟨hits.1 h, turn⟩] at actor; omega
      · omega

end Garbling.Rejecting
