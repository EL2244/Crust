import OneWayActions.Models.QueryProtocols
import OneWayActions.Machines.Programs
import Shared.Cryptography.PublicKey.Transcripts

/-!
# Assembling a list of gates from the parties' programs

Each party first tosses its coins. From then on, the top of its wires holds the messages so far, newest first, and below
them its coins. In a round, the speaker runs a program that puts its next message on top, and sends these wires. They
arrive on top of the other party's wires, so the arrangement is kept.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Function

section
variable {M : Type} {m : ℕ} (write : M → Str m)

/-- The messages so far, as they lie on top of the wires. This is the transcript read backwards. -/
def stackOf (messages : List M) : List Bool := messages.reverse.flatMap fun x => listOfStr (write x)

@[simp] theorem stackOf_concat (messages : List M) (x : M) :
    stackOf write (messages ++ [x]) = listOfStr (write x) ++ stackOf write messages := by
  simp [stackOf]

/-- After any `i` messages, the program `Q i` puts `f coins messages` on top of the wires. -/
def Oracle.PutsOnTop {r : ℕ} (O : Oracle) (Q : ℕ → StraightLine) (f : Str r → List M → List Bool) : Prop :=
  ∀ coins messages, (Q messages.length).Turns O (stackOf write messages ++ listOfStr coins)
    (f coins messages ++ (stackOf write messages ++ listOfStr coins))

end

/-- The run has produced the messages `heard`, and each party has them on top of its `coins`. -/
def Run.HasHeard (r : Run) (heard : List Bool) (coins : Party → List Bool) : Prop :=
  r.transcript = heard.reverse ∧ ∀ p, heard ++ coins p <+: r.wires p

namespace CircuitProtocol
variable {O : Oracle}

/-- The law of the final state, if the protocol starts in the state `r`. -/
def runFrom (P : CircuitProtocol) (O : Oracle) (r : Run) : Law Run := P.foldlM (fun r (p, s) => r.step p O s) r

@[simp] theorem runFrom_nil (r : Run) : runFrom [] O r = .pure r := rfl

@[simp] theorem runFrom_cons (p : Party) (s : Step) (P : CircuitProtocol) (r : Run) :
    runFrom ((p, s) :: P) O r = (r.step p O s).bind fun r => P.runFrom O r := rfl

@[simp] theorem runFrom_append (P Q : CircuitProtocol) (r : Run) :
    (P ++ Q).runFrom O r = (P.runFrom O r).bind fun r => Q.runFrom O r := List.foldlM_append

/-! ## Three kinds of block -/

/-- The party `p` tosses `n` coins. -/
def toss (p : Party) (n : ℕ) : CircuitProtocol := List.replicate n (p, .coin)

/-- The party `p` runs a program. -/
def compute (p : Party) (Q : StraightLine) : CircuitProtocol :=
  Q.map fun i => (p, i.elim (fun g => .gate g.1 g.2.1 g.2.2) fun wires => .ask wires)

/-- The party `p` sends its top `m` wires, the lowest first. -/
def announce (p : Party) (m : ℕ) : CircuitProtocol := (List.range m).reverse.map fun i => (p, .send i)

theorem runFrom_toss (p : Party) (n : ℕ) (r : Run) :
    (toss p n).runFrom O r = law fun c : Str n => ⟨update r.wires p (listOfStr c ++ r.wires p), r.transcript⟩ := by
  induction n with
  | zero => simp [toss, listOfStr]
  | succ n ih =>
    rw [toss, List.replicate_succ', runFrom_append, ← toss, ih, law_bind, law_finCons]
    refine Eq.trans (Law.bind_congr _ fun c => ?_) (Law.bind_comm _ _ _)
    rw [runFrom_cons, Run.step, ← law_bijective (e := F2.toBool) (by decide), law_map, law_bind]
    exact Law.bind_congr _ fun b => by simp [Run.push, listOfStr, List.ofFn_succ]

theorem runFrom_compute (p : Party) (Q : StraightLine) (r : Run) :
    (compute p Q).runFrom O r = .pure ⟨update r.wires p (Q.run O (r.wires p)), r.transcript⟩ := by
  induction Q generalizing r with
  | nil => simp [compute, StraightLine.run]
  | cons i Q ih =>
    have first : (compute p (i :: Q)).runFrom O r = (compute p Q).runFrom O (r.push p (i.value O (r.wires p))) := by
      cases i <;> rfl
    simp [first, ih, Run.push, StraightLine.run]

theorem runFrom_announce (p : Party) (message : List Bool) (r : Run) (top : message <+: r.wires p) :
    (announce p message.length).runFrom O r =
      .pure ⟨update r.wires (!p) (message ++ r.wires (!p)), r.transcript ++ message.reverse⟩ := by
  induction message using List.reverseRecOn generalizing r with
  | nil => simp [announce]
  | append_singleton message b ih =>
    obtain ⟨rest, wires⟩ := top
    have lowest : r.wire p message.length = b := by simp [Run.wire, ← wires]
    have first : announce p (message ++ [b]).length = (p, .send message.length) :: announce p message.length := by
      simp [announce, List.range_succ]
    rw [first, runFrom_cons, Run.step, Law.pure_eq, Law.pure_bind, ih _ (by simp [Run.push, ← wires])]
    simp [Run.push, lowest]

/-! ## The conversation -/

/-- A round keeps the arrangement of the wires. -/
theorem runFrom_round {r : Run} {heard message : List Bool} {coins : Party → List Bool} (before : r.HasHeard heard coins)
    {p : Party} {Q : StraightLine} (speaks : Q.Turns O (heard ++ coins p) (message ++ (heard ++ coins p))) :
    ∃ r' : Run, (compute p Q ++ announce p message.length).runFrom O r = .pure r' ∧
      r'.HasHeard (message ++ heard) coins := by
  have top := speaks _ (before.2 p)
  rw [runFrom_append, runFrom_compute, Law.pure_bind,
    runFrom_announce _ _ _ (by simpa using (List.prefix_append _ _).trans top)]
  refine ⟨_, rfl, by simp [before.1], fun q => ?_⟩
  obtain rfl | rfl := q.eq_or_eq_not p
  · simpa using top
  · simpa using before.2 (!p)

/-- The first `n` rounds, with messages of `m` bits. -/
def conversation (m : ℕ) (say : Party → ℕ → StraightLine) (n : ℕ) : CircuitProtocol :=
  (List.range n).flatMap fun i => compute (speaker i) (say (speaker i) i) ++ announce (speaker i) m

/-- The coins, `n` rounds, and the keys. -/
def assemble (rA rB m n : ℕ) (say key : Party → ℕ → StraightLine) : CircuitProtocol :=
  toss alice rA ++ toss bob rB ++ conversation m say n ++ compute alice (key alice n) ++ compute bob (key bob n)

variable {A B M : Type} {rA rB m : ℕ} {P : Protocol A B M F2} {secretA : Str rA → A} {secretB : Str rB → B}
  {write : M → Str m} {say key : Party → ℕ → StraightLine}
  (saysA : O.PutsOnTop write (say alice) fun c t => listOfStr (write (P.sayA (secretA c) t)))
  (saysB : O.PutsOnTop write (say bob) fun c t => listOfStr (write (P.sayB (secretB c) t)))
include saysA saysB

/-- If the programs compute the messages of `P`, then after `n` rounds both parties have heard its first `n` messages. -/
theorem runFrom_conversation (cA : Str rA) (cB : Str rB) {coins : Party → List Bool} (hA : coins alice = listOfStr cA)
    (hB : coins bob = listOfStr cB) (n : ℕ) : ∃ r : Run, (conversation m say n).runFrom O ⟨coins, []⟩ = .pure r ∧
      r.HasHeard (stackOf write (P.history (secretA cA) (secretB cB) n)) coins := by
  induction n with
  | zero => exact ⟨_, rfl, rfl, fun _ => List.prefix_rfl⟩
  | succ n ih =>
    obtain ⟨r, runs, before⟩ := ih
    rw [conversation, List.range_succ, List.flatMap_append, ← conversation, runFrom_append, runs, Protocol.history]
    have length := P.history_length (secretA cA) (secretB cB) n
    generalize P.history (secretA cA) (secretB cB) n = t at before length
    have speaks : (say (speaker n) n).Turns O (stackOf write t ++ coins (speaker n))
        (listOfStr (write (P.next (secretA cA) (secretB cB) t)) ++ (stackOf write t ++ coins (speaker n))) := by
      by_cases even : n % 2 = 0
      · simpa only [speaker, Protocol.next, length, ite_eq_left even, hA] using saysA cA t
      · simpa only [speaker, Protocol.next, length, ite_eq_right even, hB] using saysB cB t
    simpa using runFrom_round before speaks

/-- **The assembled list of gates runs the protocol.** -/
theorem run_assemble (lawA : P.secretA = law secretA) (lawB : P.secretB = law secretB)
    (keyA : O.PutsOnTop write (key alice) fun c t => [F2.toBool (P.keyA (secretA c) t)])
    (keyB : O.PutsOnTop write (key bob) fun c t => [F2.toBool (P.keyB (secretB c) t)]) :
    ((assemble rA rB m P.messages say key).run O).map (fun r => (r.transcript, r.key alice, r.key bob)) =
      P.outcome.map fun o => ((stackOf write (List.ofFn o.1)).reverse, F2.toBool o.2.1, F2.toBool o.2.2) := by
  change ((assemble rA rB m P.messages say key).runFrom O _).map _ = _
  simp only [assemble, runFrom_append, runFrom_toss, Protocol.outcome, lawA, lawB, law_bind, Law.bind_bind, Law.bind_map,
    law_map]
  -- Once the coins are fixed, the conversation and the keys are determined.
  refine Law.bind_congr _ fun cA => Law.bind_congr (unif (Str rB)) fun cB => ?_
  obtain ⟨r, runs, transcript, top⟩ := runFrom_conversation saysA saysB cA cB
    (coins := update (update (fun _ => []) alice (listOfStr cA)) bob (listOfStr cB)) (by simp) (by simp) P.messages
  obtain ⟨restA, wiresA⟩ := keyA cA (P.transcript (secretA cA) (secretB cB)) (r.wires alice) (top alice)
  obtain ⟨restB, wiresB⟩ := keyB cB (P.transcript (secretA cA) (secretB cB)) (r.wires bob) (top bob)
  rw [Protocol.transcript, Protocol.history_length] at wiresA wiresB
  rw [update_of_ne (show bob ≠ alice by decide), List.append_nil, List.append_nil, runs]
  simp [runFrom_compute, Run.key, ← wiresA, ← wiresB, transcript, Protocol.ofFn_view, Protocol.transcript]

end CircuitProtocol
end OneWayActions
