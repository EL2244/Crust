import Garbling.Rejecting.Real
import Garbling.Rejecting.BadEvents

/-!
# Eve follows the imagined conversation

Until a bad event occurs, the views stay disjoint, the messages and keys of the process are the real ones, and Eve
computes the states of the process from the real transcript and the real oracle.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

variable {σ : Setting} {ω : σ.Sample} {t : ℕ}

/-- The transcript and the keys of the real execution. -/
def real (ω : σ.Sample) : σ.C.Outcome := (σ.C.rest σ.n [] ω.2).run (oracle σ.F ω.1)

/-- The outcome if the remaining rounds were run with the real oracle. -/
def Board.finish (B : Board σ) (m : Party → σ.C.Mem) (H : Table) : σ.C.Outcome :=
  (σ.C.rest (σ.n - B.msgs.length) B.msgs m).run (oracle σ.F H)

/-- After `t` actions the process is still in step with the real execution. -/
structure InStep (ω : σ.Sample) (t : ℕ) : Prop where
  disjoint : DisjointAt ω t
  evals : ∀ e r, (state ω t).board.pub (.eval e) = some r → oracle σ.F ω.1 (.eval e) = r
  finish : (state ω t).board.finish (fun p => (viewAt ω t p).mem) ω.1 = real ω

/-- (Guess), (Intersection) or (Wrong-party) occurs in action number `t`. -/
def BadAt (ω : σ.Sample) (t : ℕ) : Prop := GuessAt ω t ∨ Occurs Intersection t ω ∨ Occurs WrongParty t ω

/-- An operation changes neither the messages nor the memory of the party. -/
theorem Board.operation {B : Board σ} {act : Action} (h : act ≠ .turn) (w : View σ) (H : Table) :
    (B.post (B.reply act w H)).msgs = B.msgs ∧ (B.perform act w H).mem = w.mem := by
  cases act with
  | turn => exact absurd rfl h
  | examine p e =>
    simp only [reply, perform, task]
    cases first (B.pub.Private w.known e) with
    | none => exact ⟨rfl, rfl⟩
    | some z => dsimp only; split_ifs <;> simp [post]
  | _ => exact ⟨rfl, rfl⟩

/-- A round in which the sender's answers are the oracle's is a round of the real execution. -/
theorem Board.round {B : Board σ} {v : Party → View σ} {H : Table} (permitted : B.Permits .turn)
    (h : (B.pub.carryOut σ.F (σ.C.speak (v (B.actor .turn)).mem B.msgs) (v (B.actor .turn)).known).run H =
      (σ.C.speak (v (B.actor .turn)).mem B.msgs).run (oracle σ.F H)) :
    (B.post (B.reply .turn (v (B.actor .turn)) H)).finish
        (Function.update (fun p => (v p).mem) (B.actor .turn) (B.perform .turn (v (B.actor .turn)) H).mem) H =
      B.finish (fun p => (v p).mem) H ∧
    (B.observe (B.finish (fun p => (v p).mem) H).1 .turn).run (eveOracle σ.F H) =
      B.reply .turn (v (B.actor .turn)) H := by
  have rounds : σ.n - B.msgs.length = σ.n - (B.msgs.length + 1) + 1 := by have : B.msgs.length < σ.n := permitted; omega
  simp only [finish, reply, perform, task, QueryAlg.run_map, h, post, observe, QueryAlg.run_ret, List.length_append,
    List.length_singleton]
  rw [rounds, Conversation.rest, QueryAlg.run_bind]
  refine ⟨rfl, ?_⟩
  simp only [actor]
  generalize (σ.C.speak _ B.msgs).run (oracle σ.F H) = out
  obtain ⟨more, eq⟩ := σ.C.prefix_rest (σ.n - (B.msgs.length + 1)) (B.msgs ++ [out.1])
    (Function.update (fun p => (v p).mem) (sender B.msgs.length) out.2) (oracle σ.F H)
  simp [← eq]

/-- An action without a bad event keeps the process in step, and Eve obtains its announcement from the real oracle. -/
theorem InStep.succ (h : InStep ω t) (possible : ω ∈ σ.samples.support) (free : CollisionFree σ.n ω.1)
    (good : ¬BadAt ω t) :
    InStep ω (t + 1) ∧ ((state ω t).board.observe (real ω).1 (state ω t).action).run (eveOracle σ.F ω.1) =
      (state ω t).news (seedOf ω (state ω t).actor) := by
  have agrees (p) : Agrees ω.1 (viewAt ω t p).known := agrees_view ω t p (seedOf ω p)
  have truthful (p) : Truthful σ (state ω t).board.pub ω.1 (viewAt ω t p).known :=
    ⟨eval_eq_error (Law.mem_support_prod.1 possible).1, free, trueOf_state ω t, h.evals,
      fun _ => small_published ω t, agrees p⟩
  have lists (p : Party) (q) (hq : q ∈ listed ω t) :
      (q, ω.1 q) ∈ (viewAt ω t p).known ∨ (q, ω.1 q) ∈ (viewAt ω t p.other).known := by
    obtain ⟨p', r, mem⟩ := mem_listed.1 hq
    obtain rfl : ω.1 q = r := agrees p' _ mem
    rcases p.eq_or_other p' with rfl | rfl
    exacts [.inl mem, .inr mem]
  have misses (quiet : (state ω t).Quiet) (q)
      (hq : q ∈ ((state ω t).board.task (viewAt ω t (state ω t).actor) (state ω t).action).asked ω.1) :
      ¬(state ω t).board.pub.Holds (viewAt ω t (state ω t).actor.other).known q :=
    fun held => good (.inr (.inl ⟨h.disjoint, quiet, q, hq, held⟩))
  have mems : (fun p => (viewAt ω (t + 1) p).mem) = Function.update (fun p => (viewAt ω t p).mem) (state ω t).actor
      ((state ω t).board.perform (state ω t).action (viewAt ω t (state ω t).actor) ω.1).mem := funext fun p => by
    rcases (state ω t).actor.eq_or_other p with rfl | rfl <;> simp [viewAt_succ_actor, viewAt_succ_other]
  -- The announcement is the one that Eve obtains, and the outcome is unchanged.
  have ⟨finish, observed⟩ : (state ω (t + 1)).board.finish (fun p => (viewAt ω (t + 1) p).mem) ω.1 = real ω ∧
      ((state ω t).board.observe (real ω).1 (state ω t).action).run (eveOracle σ.F ω.1) =
        (state ω t).board.reply (state ω t).action (viewAt ω t (state ω t).actor) ω.1 := by
    have allowed := (state ω t).allows_action
    have permitted := (state ω t).permits_action
    have honest := fun guess => good (.inl (.inr guess))
    rw [mems, board_succ, ← h.finish]
    by_cases turn : (state ω t).action = .turn
    · rw [State.actor, turn] at misses honest ⊢
      rw [turn] at allowed permitted
      simp only [Board.task, QueryAlg.asked_map, guesses_map] at misses honest
      exact Board.round permitted ((truthful _).run_carryOut (agrees _) (lists _) (misses allowed.1) honest)
    refine ⟨?_, ?_⟩
    · simp only [Board.finish, Board.operation turn]
      rw [Function.update_eq_self (state ω t).actor fun p => (viewAt ω t p).mem]
    cases act : (state ω t).action <;> rw [act] at misses honest allowed permitted
    · rw [Board.observe, ite_eq_left ((sound_state ω t possible).learn_short allowed)]
      exact congrArg (News.entry _) (oracle_plain permitted)
    · exact (truthful _).examine (agrees _) (lists _) permitted ((sound_state ω t possible).examine_short allowed)
        (fun held => good (.inr (.inr ⟨h.disjoint, _, _, act, held⟩)))
        (fun guess => good (.inl (.inl ⟨_, ⟨_, act⟩, guess⟩))) (misses allowed.1) honest _
    · exact absurd act turn
    · rfl
  refine ⟨⟨?_, fun e r listed => ?_, finish⟩, observed⟩
  · -- A new entry of the acting party's list is published, or is not held by the other party.
    rw [disjointAt_iff (state ω t).actor, viewAt_succ_actor, viewAt_succ_other, Apart, Set.disjoint_left]
    rintro q ⟨plain, unpublished, r, mem⟩ ⟨-, -, theirs⟩
    have before := Board.none_of_post unpublished
    rcases List.mem_append.1 mem with new | old
    · have asked := (QueryAlg.mem_trace.1 new).1
      rcases (state ω t).quiet_or_learn with quiet | ⟨p, q', act⟩
      · exact misses quiet q asked (.inl ⟨plain, before, theirs⟩)
      · obtain rfl : q = q' := by simpa [act, Board.task] using asked
        rw [board_succ, act] at unpublished
        exact Board.post_entry_ne_none unpublished
    · exact Set.disjoint_left.1 (h.disjoint _) ⟨plain, before, r, old⟩ ⟨plain, before, theirs⟩
  · exact (Board.of_post_eq_some listed).elim (h.evals e r) fun news => Board.observe_eval (observed.trans news)

/-- Eve's computation of the state after `t` actions. -/
def follow (σ : Setting) (tr : List σ.C.Msg) : ℕ → QueryAlg EveQuery Answer (State σ)
  | 0 => (askAll (fun _ => .error) ((smallQueries σ.n).toList.map .ask)).map fun answers =>
      .initial σ (smallEntries σ.n fun q => answers (.ask q))
  | t + 1 => (follow σ tr t).bind fun S => (S.board.observe tr S.action).map S.next

theorem follow_cost (tr : List σ.C.Msg) (t : ℕ) :
    (follow σ tr t).CostsAtMost EveQuery.length (∑ q ∈ smallQueries σ.n, q.length + t * (6 * σ.n)) := by
  induction t with
  | zero => exact ((costsAtMost_askAll _ _ _).map _).mono (by simp [Function.comp_def, EveQuery.length])
  | succ t ih => exact (ih.bind fun S => (S.board.observe_cost tr _).map _).mono (by rw [Nat.succ_mul t]; omega)

/-- Until a bad event occurs, Eve computes the states of the process. -/
theorem run_follow (possible : ω ∈ σ.samples.support) (free : CollisionFree σ.n ω.1) (good : ∀ i < t, ¬BadAt ω i) :
    InStep ω t ∧ (follow σ (real ω).1 t).run (eveOracle σ.F ω.1) = state ω t := by
  induction t with
  | zero =>
    refine ⟨⟨fun p => Set.disjoint_left.2 ?_, fun e r listed => ?_, rfl⟩, ?_⟩
    · rintro q ⟨-, unpublished, r, mem⟩
      obtain ⟨q, small, ⟨⟩⟩ := List.mem_map.1 mem
      simp [state, State.initial, smallEntries, Finset.mem_toList.1 small] at unpublished
    · simp [state, State.initial, smallEntries, mem_smallQueries] at listed
    · rw [follow, QueryAlg.run_map]
      refine congrArg (State.initial σ) (funext fun q => ?_)
      unfold smallEntries
      split_ifs with small
      · obtain ⟨z, rfl, -⟩ := mem_smallQueries.1 small
        simp [run_askAll, small, eveOracle]
      · rfl
  | succ t ih =>
    obtain ⟨inStep, same⟩ := ih fun i hi => good i (by omega)
    obtain ⟨inStep', observed⟩ := inStep.succ possible free (good t (by omega))
    exact ⟨inStep', by rw [follow, QueryAlg.run_bind, same, QueryAlg.run_map, observed]; rfl⟩

/-- Once the process has ended, nothing changes. -/
theorem state_of_stop (stop : (state ω t).action = .stop) (k : ℕ) : state ω (t + k) = state ω t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, state, ih]
    simp [State.next, State.news, stop, Board.reply, Board.perform, Board.task, Board.post]

/-- The eavesdropper follows the process for `n⁶` actions, samples a view for Alice, and outputs its key. -/
def eve (σ : Setting) (tr : List σ.C.Msg) : RandAlg EveQuery Answer σ.C.Key :=
  .after (follow σ tr (σ.n ^ 6)) fun S => .sample (S.law .alice) fun a => .ret (σ.C.key a.mem)

theorem eve_cost (tr : List σ.C.Msg) :
    (eve σ tr).CostsAtMost EveQuery.length (∑ q ∈ smallQueries σ.n, q.length + σ.n ^ 6 * (6 * σ.n)) := by
  unfold eve
  exact RandAlg.costsAtMost_after (n := 0) (follow_cost tr (σ.n ^ 6)) (by simp)

end Garbling.Rejecting
