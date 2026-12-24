import OneWayActions.Attack.Exchange

/-!
# The stage after a given number of messages

Eve sees the messages so far, and the replies to her own lookups. Here we check that this view has the cut-and-paste property
that the exchange lemma asks for.
-/

noncomputable section
namespace OneWayActions.Attack
open Cryptography Classical

/-- The lookups that Eve makes, given the messages so far. -/
abbrev Spy (I : Type) : Type := List Bool → TableAlg I Unit

/-- The messages, and Eve's lookups with their replies. -/
abbrev View (I : Type) : Type := List Bool × List (Lookup I × (I → Option (List Bool)))

namespace Target
variable {I C : Type} [Entries I] (T : Target I C) (t : ℕ) (x : Execution I C)

/-- The first `t` messages. -/
def messages : List Bool := (T.protocol.talk x.coins t).run x.table.reply

/-- The algorithm that computes the next one. -/
def say : TableAlg I Bool := T.protocol.say (x.coins (speaker t)) (T.messages t x)

/-- The lookups that the party `p` makes for the first `t` messages. -/
def asked : ℕ → Party → Execution I C → List (Lookup I)
  | 0, _, _ => []
  | t + 1, p, x => asked t p x ++ if p = speaker t then (T.say t x).asked x.table.reply else []

/-- Eve's view after `t` messages. -/
def view (t : ℕ) (eve : Spy I) (x : Execution I C) : View I :=
  (T.messages t x, (eve (T.messages t x)).trace x.table.reply)

theorem messages_succ : T.messages (t + 1) x = T.messages t x ++ [(T.say t x).run x.table.reply] := by
  simp [messages, say, QueryProtocol.talk]

theorem length_messages : (T.messages t x).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [messages_succ, ih]

variable {T t x} {y : Execution I C} {eve : Spy I}

theorem take_messages {t' : ℕ} (le : t ≤ t') : (T.messages t' x).take t = T.messages t x := by
  induction t', le using Nat.le_induction with
  | base => exact List.take_of_length_le (T.length_messages t x).le
  | succ t' le ih => rw [messages_succ, List.take_append_of_le_length (by rwa [length_messages]), ih]

theorem messages_eq_of_succ (same : T.messages (t + 1) y = T.messages (t + 1) x) : T.messages t y = T.messages t x := by
  rw [← take_messages t.le_succ, same, take_messages t.le_succ]

/-- The parties make lookups for their messages, and then for their keys. -/
theorem lookups_eq : T.lookups x = (T.protocol.talk x.coins T.protocol.messages).asked x.table.reply ++
    [alice, bob].flatMap fun p => (T.protocol.key p (x.coins p) (T.messages T.protocol.messages x)).asked x.table.reply := by
  simp [lookups, messages, QueryProtocol.play]

theorem say_subset (lt : t < T.protocol.messages) : (T.say t x).asked x.table.reply ⊆ T.lookups x := by
  rw [lookups_eq]
  refine List.subset_append_of_subset_left _ ?_
  generalize T.protocol.messages = t' at lt
  induction t', lt using Nat.le_induction with
  | base => simp [QueryProtocol.talk, say, messages]
  | succ t' _ ih =>
    rw [QueryProtocol.talk, QueryAlg.asked_bind]
    exact List.subset_append_of_subset_left _ ih

theorem asked_subset (le : t ≤ T.protocol.messages) (p : Party) : T.asked t p x ⊆ T.lookups x := by
  induction t with
  | zero => exact List.nil_subset _
  | succ t ih =>
    refine List.append_subset.2 ⟨ih (t.le_succ.trans le), ?_⟩
    split_ifs
    exacts [say_subset le, List.nil_subset _]

/-- A speaker who has seen the same as before does the same as before. -/
theorem say_eq (same : T.messages t y = T.messages t x) (replays : y.Replays x (speaker t) (T.asked (t + 1) (speaker t) x)) :
    (T.say t y).asked y.table.reply = (T.say t x).asked x.table.reply ∧
      (T.say t y).run y.table.reply = (T.say t x).run x.table.reply := by
  have replies (a : Lookup I) (mem : a ∈ (T.say t x).asked x.table.reply) : y.table.reply a = x.table.reply a :=
    replays.reply a (by simp [asked, mem])
  rw [show T.say t y = T.say t x by rw [say, say, same, replays.coins]]
  exact ⟨QueryAlg.asked_congr replies, QueryAlg.run_congr replies⟩

/-- So a party that replays an execution with the same messages makes the same lookups. -/
theorem asked_eq {p : Party} (same : T.messages t y = T.messages t x) (replays : y.Replays x p (T.asked t p x)) :
    T.asked t p y = T.asked t p x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [asked, asked, ih (messages_eq_of_succ same) (replays.mono (List.subset_append_left _ _))]
    split_ifs with speaks
    · rw [(say_eq (messages_eq_of_succ same) (speaks ▸ replays)).1]
    · rfl

/-- If each party replays an execution with these messages, then these messages are sent. -/
theorem messages_eq {p : Party} {x' : Execution I C} (same : T.messages t x' = T.messages t x)
    (first : y.Replays x p (T.asked t p x)) (second : y.Replays x' (!p) (T.asked t (!p) x')) :
    T.messages t y = T.messages t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have earlier := ih (messages_eq_of_succ same) (first.mono (List.subset_append_left _ _))
      (second.mono (List.subset_append_left _ _))
    obtain speaks | speaks : p = speaker t ∨ (!p) = speaker t := by cases p <;> cases speaker t <;> simp
    · rw [messages_succ, messages_succ, (say_eq earlier (speaks ▸ first)).2, earlier]
    · have earlier' := earlier.trans (messages_eq_of_succ same).symm
      rw [← same, messages_succ, messages_succ, (say_eq earlier' (speaks ▸ second)).2, earlier']

/-- Two executions look the same to Eve if they have the same messages, and give the same replies to her lookups. -/
theorem view_eq_iff : T.view t eve y = T.view t eve x ↔ T.messages t y = T.messages t x ∧
    ∀ a ∈ (eve (T.messages t x)).asked x.table.reply, y.table.reply a = x.table.reply a := by
  rw [view, view, Prod.mk.injEq]
  exact and_congr_right fun same => by rw [same, QueryAlg.trace_eq_iff, QueryAlg.agrees_trace_iff]

/-- The stage after `t` messages. -/
def stage (le : t ≤ T.protocol.messages) (eve : Spy I) : Stage T (View I) where
  view := T.view t eve
  asked := T.asked t
  asked_subset p _ := asked_subset le p
  asked_eq same replays := asked_eq (view_eq_iff.1 same).1 replays
  view_eq {p x x' y} same mixture first second := by
    obtain ⟨messages, replies⟩ := view_eq_iff.1 same
    refine view_eq_iff.2 ⟨messages_eq messages first second, fun a mem => reply_eq_iff.2 fun i hits => ?_⟩
    -- Eve gets the same reply from both tables, and so from any mixture.
    refine (mixture i).elim id fun other => other.trans (reply_eq_iff.1 (replies a mem) i ?_)
    rwa [← a.hits_congr other]

end Target
end OneWayActions.Attack
