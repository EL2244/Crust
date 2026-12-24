import EvaluationWithoutOT.Attacks.Executions

/-!
# Running a protocol one query at a time

A round in which each party may make `n` queries becomes a block of `2n + 1` alternating moves. In the first `2n` moves
the parties work in silence, and in the last one the speaker sends the real message. As the length of a block is odd,
that move falls to Alice and Bob in turn.
-/

noncomputable section
namespace EvaluationWithoutOT.OneQueryAtATime
open Cryptography (QueryAlg)

variable {Q R M X α : Type}

open Classical in
/-- The next query of an algorithm, or the dummy `d`. -/
def nextQuery (ok : Set Q) (d : Q) : QueryAlg Q R α → Q
  | .ret _ => d
  | .ask q _ => if q ∈ ok then q else d

/-- What is left of an algorithm after the answer `r`. -/
def advance (r : R) : QueryAlg Q R α → QueryAlg Q R α
  | .ret a => .ret a
  | .ask _ k => k r

/-- The output of an algorithm that has finished. -/
def result : QueryAlg Q R α → Option α
  | .ret a => some a
  | .ask _ _ => none

structure Memory (Q R M X : Type) where
  /-- For each transcript, what is left of the computation of the next message and of a private value. -/
  work : List M → QueryAlg Q R (M × X)
  /-- The result for the present transcript, once it is ready. -/
  latest : Option (M × X)
  /-- The party's last move ended a block. -/
  sends : Bool

open Classical in
/-- In each move, a party advances its computation for the present transcript by one query. -/
def dialogue (ok : Set Q) (d : Q) (n : ℕ) (start : Party → Law (Memory Q R M X)) :
    Dialogue Q R (Memory Q R M X) (Option M) where
  start := start
  mover := speaker
  ask l v := nextQuery ok d (v.work l.reduceOption)
  learn l v r :=
    let rest := advance r (v.work l.reduceOption)
    ⟨Function.update v.work l.reduceOption rest, result rest, l.length % (2 * n + 1) = 2 * n⟩
  say v := if v.sends then v.latest.map (·.1) else none

/-- The messages of the dialogue when the real messages are `t`, and `i` moves of the next block have been made. -/
def padded (n : ℕ) (t : List M) (i : ℕ) : List (Option M) :=
  (t.flatMap fun m => List.replicate (2 * n) none ++ [some m]) ++ List.replicate i none

variable {ok : Set Q} {d : Q} {n i j : ℕ} {start : Party → Law (Memory Q R M X)} {O : Q → R} {t : List M}

theorem reduceOption_padded : (padded n t i).reduceOption = t := by
  simp [padded, List.reduceOption, List.filterMap_flatMap]

theorem length_padded : (padded n t i).length = t.length * (2 * n + 1) + i := by simp [padded]

theorem asksOnly (hd : d ∈ ok) : (dialogue ok d n start).AsksOnly ok := fun l v => by
  simp only [dialogue, nextQuery]
  split
  · exact hd
  · split_ifs <;> assumption

theorem advance_spec {A : QueryAlg Q R α} (h : A.AsksWithin ok n) :
    (advance (O (nextQuery ok d A)) A).AsksWithin ok (n - 1) ∧ (advance (O (nextQuery ok d A)) A).run O = A.run O := by
  match A, n, h with
  | .ret a, _, _ => simp [advance]
  | .ask q k, n + 1, h => simp [advance, nextQuery, h.1, h.2]

/-- The party is on its way to computing `goal`, and has made `j` moves since the transcript became `t`. -/
structure OnTrack (ok : Set Q) (n : ℕ) (O : Q → R) (goal : List M → M × X) (t : List M) (j : ℕ)
    (v : Memory Q R M X) : Prop where
  right : ∀ l, (v.work l).AsksWithin ok n ∧ (v.work l).run O = goal l
  left : (v.work t).AsksWithin ok (n - j)
  done : 0 < j → n ≤ j → v.latest = some (goal t)

theorem OnTrack.learn {goal : List M → M × X} {v : Memory Q R M X} (h : OnTrack ok n O goal t j v) :
    OnTrack ok n O goal t (j + 1)
      ((dialogue ok d n start).learn (padded n t i) v (O ((dialogue ok d n start).ask (padded n t i) v))) := by
  obtain ⟨fewer, same⟩ := advance_spec (d := d) (O := O) h.left
  rw [(h.right t).2] at same
  dsimp only [dialogue]
  rw [reduceOption_padded]
  refine ⟨fun l => ?_, by simpa [Nat.sub_sub] using fewer, fun _ le => ?_⟩
  · by_cases e : l = t
    · simpa [e] using And.intro (fewer.mono (n := n) (fun _ => id) (by omega)) same
    · simpa [e] using h.right l
  · dsimp only
    rw [show n - j - 1 = 0 by omega] at fewer
    generalize advance _ (v.work t) = A at fewer same
    cases A <;> simp_all [result]

variable (ok n O) in
/-- The real messages are `t`, and `i` moves of the next block have been made. -/
structure At (goal : Party → List M → M × X) (t : List M) (i : ℕ)
    (s : Dialogue.State Q (Memory Q R M X) (Option M)) : Prop where
  messages : s.messages = padded n t i
  memory : ∀ p, OnTrack ok n O (goal p) t (if p = speaker t.length then (i + 1) / 2 else i / 2) (s.memory p)

variable {goal : Party → List M → M × X} {s : Dialogue.State Q (Memory Q R M X) (Option M)}

theorem mover_padded : (dialogue ok d n start).mover (padded n t i).length = speaker t.length ↔ i % 2 = 0 := by
  simp only [dialogue, length_padded, speaker, decide_eq_decide]
  rw [show t.length * (2 * n + 1) = 2 * (t.length * n) + t.length by ring]
  omega

theorem say_learn (le : i ≤ 2 * n) (v : Memory Q R M X) (r : R) :
    (dialogue ok d n start).say ((dialogue ok d n start).learn (padded n t i) v r) =
      if i = 2 * n then ((dialogue ok d n start).learn (padded n t i) v r).latest.map (·.1) else none := by
  have : (padded n t i).length % (2 * n + 1) = i := by
    rw [length_padded, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [dialogue, this, decide_eq_true_eq]

/-- A silent move. -/
theorem At.work (h : At ok n O goal t i s) (lt : i < 2 * n) :
    At ok n O goal t (i + 1) ((dialogue ok d n start).move O s) := by
  have mover := mover_padded (ok := ok) (d := d) (n := n) (start := start) (t := t) (i := i)
  simp only [Dialogue.move, h.messages, say_learn lt.le, ite_eq_right lt.ne]
  generalize (dialogue ok d n start).mover _ = m at mover
  refine ⟨by simp [padded, List.replicate_succ'], fun p => ?_⟩
  have count : (if p = speaker t.length then (i + 1 + 1) / 2 else (i + 1) / 2) =
      (if p = speaker t.length then (i + 1) / 2 else i / 2) + if p = m then 1 else 0 := by
    generalize speaker t.length = b at mover
    cases p <;> cases m <;> cases b <;> simp at mover ⊢ <;> omega
  rw [count]
  by_cases e : p = m
  · subst e
    simpa using (h.memory p).learn
  · simpa [e] using h.memory p

/-- The last move of a block carries the real message. -/
theorem At.speak (h : At ok n O goal t (2 * n) s) :
    At ok n O goal (t ++ [(goal (speaker t.length) t).1]) 0 ((dialogue ok d n start).move O s) := by
  have last := (h.memory (speaker t.length)).learn (d := d) (start := start) (i := 2 * n)
  rw [ite_eq_left rfl] at last
  simp only [Dialogue.move, h.messages, mover_padded.2 (Nat.mul_mod_right 2 n), say_learn le_rfl,
    last.done (by omega) (by omega)]
  refine ⟨by simp [padded], fun p => ?_⟩
  have restart {g : List M → M × X} {j t'} {v : Memory Q R M X} (h : OnTrack ok n O g t j v) :
      OnTrack ok n O g t' 0 v :=
    ⟨h.right, (h.right t').1, by simp⟩
  by_cases e : p = speaker t.length
  · subst e
    simpa using restart last
  · simpa [e] using restart (h.memory p)

/-- Just before each real message, both parties have finished their work on the transcript so far. -/
theorem run_spec (pos : 0 < n) {v : Memory Q R M X × Memory Q R M X} {history : ℕ → List M}
    (right : ∀ p l, ((side v p).work l).AsksWithin ok n ∧ ((side v p).work l).run O = goal p l) (zero : history 0 = [])
    (succ : ∀ k, history (k + 1) = history k ++ [(goal (speaker (history k).length) (history k)).1]) (k : ℕ) :
    let s := (dialogue ok d n start).run O v (k * (2 * n + 1) + 2 * n)
    s.messages = padded n (history k) (2 * n) ∧ ∀ p, (s.memory p).latest = some (goal p (history k)) := by
  have block {t : List M} {time : ℕ} (h : At ok n O goal t 0 ((dialogue ok d n start).run O v time)) :
      ∀ i ≤ 2 * n, At ok n O goal t i ((dialogue ok d n start).run O v (time + i)) := by
    intro i hi
    induction i with
    | zero => exact h
    | succ i ih => exact (ih (by omega)).work hi
  have blockStart : At ok n O goal (history k) 0 ((dialogue ok d n start).run O v (k * (2 * n + 1))) := by
    induction k with
    | zero =>
      rw [zero, Nat.zero_mul]
      exact ⟨rfl, fun p => ⟨right p, by simpa [Dialogue.run] using (right p []).1, by simp⟩⟩
    | succ k ih =>
      rw [succ, Nat.succ_mul k]
      exact (block ih _ le_rfl).speak
  have h := block blockStart _ le_rfl
  exact ⟨h.messages, fun p => (h.memory p).done (by split_ifs <;> omega) (by split_ifs <;> omega)⟩

end EvaluationWithoutOT.OneQueryAtATime
