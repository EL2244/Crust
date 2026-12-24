import OneWayActions.Models.QueryProtocols
import Shared.Complexity.PolyTime.Bridge

/-!
# A list of gates as a protocol in which only queries count

The parties toss all their coins in advance, one for each step. Each step gets two messages, one from Alice and one from
Bob, which are 0 unless that party sends a bit in that step. To find its next message, a party replays the steps so far
from its own coins and the messages.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

variable {T : ℕ}

/-! ## Tossing the coins in advance -/

/-- The effect of a step whose coin has been tossed already. -/
def Run.stepWith (r : Run) (O : Oracle) (coin : Bool) : Party × Step → Run
  | (p, .coin) => r.push p coin
  | (p, .gate f i j) => r.push p (f (r.wire p i) (r.wire p j))
  | (p, .ask wires) => r.push p (O (wires.map (r.wire p)))
  | (p, .send i) => { r.push (!p) (r.wire p i) with transcript := r.transcript ++ [r.wire p i] }

theorem Run.step_eq_law (r : Run) (O : Oracle) (s : Party × Step) :
    r.step s.1 O s.2 = law fun c : F2 => r.stepWith O (c = 1) s := by
  obtain ⟨p, _ | _ | _ | _⟩ := s
  case coin => exact (law_comp (law_bijective (e := fun c : F2 => decide (c = 1)) (by decide)) (r.push p)).symm
  all_goals exact (law_const _).symm

/-- The coin for step number `i`. -/
def coinAt (c : Str T) (i : ℕ) : Bool := if h : i < T then c ⟨i, h⟩ = 1 else false

namespace CircuitProtocol
variable (P : CircuitProtocol) (O : Oracle)

/-- Step number `i`. -/
def step (i : ℕ) : Party × Step := P[i]?.getD (alice, .coin)

/-- The state after `i` steps with the given coins. -/
def after (coins : Party → Str T) : ℕ → Run
  | 0 => ⟨fun _ => [], []⟩
  | i + 1 => (after coins i).stepWith O (coinAt (coins (P.step i).1) i) (P.step i)

theorem after_congr {coins coins' : Party → Str T} {i : ℕ} (same : ∀ p, ∀ j < i, coinAt (coins p) j = coinAt (coins' p) j) :
    P.after O coins i = P.after O coins' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [after, after, ih fun p j lt => same p j (by omega), same _ i i.lt_succ_self]

/-- The coin of a step is independent of the state before it. -/
theorem law_after_succ {i : ℕ} (lt : i < T) : (law fun coins : Party → Str T => P.after O coins (i + 1)) =
    (law fun coins : Party → Str T => P.after O coins i).bind fun r => r.step (P.step i).1 O (P.step i).2 := by
  -- Adding a bit `c` to the coins for this step changes neither their law nor the state before the step.
  have flip (c : F2) : (law fun coins : Party → Str T => P.after O coins (i + 1)) = law fun coins : Party → Str T =>
      (P.after O coins i).stepWith O (coins (P.step i).1 ⟨i, lt⟩ + c = 1) (P.step i) := by
    rw [← law_comp (law_add_right (Ω := Party → Str T) fun _ j => if j.val = i then c else 0)]
    refine law_congr fun coins => ?_
    rw [after, P.after_congr O (coins' := coins) fun p j earlier => by simp [coinAt, earlier.ne]]
    simp [coinAt, lt]
  rw [← Law.bind_const (unif F2) (law _), Law.bind_congr _ flip, law_bind]
  refine (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun coins => ?_)
  rw [Run.step_eq_law]
  exact law_comp (law_add_left (coins (P.step i).1 ⟨i, lt⟩)) fun c => (P.after O coins i).stepWith O (c = 1) (P.step i)

/-- It makes no difference when the coins are tossed. -/
theorem run_eq_law (enough : P.length ≤ T) : P.run O = law fun coins : Party → Str T => P.after O coins P.length := by
  suffices ∀ i ≤ P.length, run (P.take i) O = law fun coins : Party → Str T => P.after O coins i by
    simpa using this _ le_rfl
  intro i le
  induction i with
  | zero => exact (law_const _).symm
  | succ i ih =>
    rw [P.law_after_succ O (by omega), ← ih (by omega), List.take_add_one, step, List.getElem?_eq_getElem le, run,
      List.foldlM_append]
    rfl

/-! ## What each party can compute -/

/-- The message of the party `p`, whose wires are `w`, for a step. -/
def utter (p : Party) (w : List Bool) : Party × Step → Bool
  | (q, .send i) => p == q && w.getD i false
  | _ => false

/-- The party `p` updates its wires `w`, given its coin for the step and the bit that is sent in it. -/
def follow (p : Party) (w : List Bool) (coin sent : Bool) : Party × Step → QueryAlg (List Bool) Bool (List Bool)
  | (q, .coin) => .ret (if p = q then coin :: w else w)
  | (q, .gate f i j) => .ret (if p = q then f (w.getD i false) (w.getD j false) :: w else w)
  | (q, .ask wires) => if p = q then .ask (wires.map (w.getD · false)) fun b => .ret (b :: w) else .ret w
  | (q, .send _) => .ret (if p = q then w else sent :: w)

/-- That gives the party's true wires after the step. -/
theorem run_follow (r : Run) (coin : Party → Bool) (p : Party) (s : Party × Step) :
    (follow p (r.wires p) (coin p) (utter alice (r.wires alice) s || utter bob (r.wires bob) s) s).run O =
      (r.stepWith O (coin s.1) s).wires p := by
  have wire (p : Party) : r.wire p = fun i => (r.wires p).getD i false := rfl
  obtain ⟨q, s⟩ := s
  cases p <;> cases q <;> cases s <;> simp [follow, utter, Run.stepWith, Run.push, wire]

/-- The wires of `p` after `i` steps, computed from its coins `c` and the messages `t`. -/
def replay (p : Party) (c : Str T) (t : List Bool) : ℕ → QueryAlg (List Bool) Bool (List Bool)
  | 0 => .ret []
  | i + 1 => (replay p c t i).bind fun w =>
    follow p w (coinAt c i) (t.getD (2 * i) false || t.getD (2 * i + 1) false) (P.step i)

/-- The query protocol that goes with a list of gates. -/
def toQueryProtocol (T : ℕ) : QueryProtocol (List Bool) Bool (Str T) where
  messages := 2 * P.length
  say c t := (P.replay (speaker t.length) c t (t.length / 2)).map fun w => utter (speaker t.length) w (P.step (t.length / 2))
  key p c t := (P.replay p c t P.length).map (·.headD false)

/-- Its message number `m`, in terms of the state of the run. -/
def message (coins : Party → Str T) (m : ℕ) : Bool :=
  utter (speaker m) ((P.after O coins (m / 2)).wires (speaker m)) (P.step (m / 2))

/-- A party that has heard the messages of the first `i` steps replays them correctly. -/
theorem run_replay (coins : Party → Str T) (p : Party) {i m : ℕ} (le : 2 * i ≤ m) :
    (P.replay p (coins p) ((List.range m).map (P.message O coins)) i).run O = (P.after O coins i).wires p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have heard (j : ℕ) (lt : j < m) : ((List.range m).map (P.message O coins)).getD j false = P.message O coins j := by
      simp [lt]
    rw [replay, QueryAlg.run_bind, ih (by omega), heard _ (by omega), heard _ (by omega), after,
      ← run_follow O _ (fun p => coinAt (coins p) i)]
    simp [message, speaker, Nat.mul_add_div]

theorem run_talk (coins : Party → Str T) (m : ℕ) :
    ((P.toQueryProtocol T).talk coins m).run O = (List.range m).map (P.message O coins) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [QueryProtocol.talk, QueryAlg.run_bind, ih]
    simp [toQueryProtocol, P.run_replay O coins _ (Nat.mul_div_le m 2), List.range_succ, message]

theorem run_play (coins : Party → Str T) : ((P.toQueryProtocol T).play coins).run O =
    ⟨(List.range (2 * P.length)).map (P.message O coins), (P.after O coins P.length).key⟩ := by
  simp only [QueryProtocol.play, QueryAlg.run_bind, QueryAlg.run_map, run_talk]
  simp only [toQueryProtocol, QueryAlg.run_map, P.run_replay O coins _ le_rfl]
  exact congrArg _ (funext fun p => by cases p <;> rfl)

/-- The transcript after a step determines the transcript before it, and both messages of the step. -/
theorem utter_eq_of_transcript_eq {O O' : Oracle} {r r' : Run} {c c' : Bool} {s : Party × Step}
    (same : (r.stepWith O c s).transcript = (r'.stepWith O' c' s).transcript) :
    r.transcript = r'.transcript ∧ ∀ p, utter p (r.wires p) s = utter p (r'.wires p) s := by
  obtain ⟨q, s⟩ := s
  cases q <;> cases s <;> simpa [Run.stepWith, Run.push, Run.wire, utter] using same

/-- So the messages say no more than the transcript. -/
theorem message_eq_of_transcript_eq {O O' : Oracle} {coins coins' : Party → Str T} {i : ℕ}
    (same : (P.after O coins i).transcript = (P.after O' coins' i).transcript) :
    ∀ m < 2 * i, P.message O coins m = P.message O' coins' m := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro m lt
    obtain ⟨before, now⟩ := utter_eq_of_transcript_eq same
    by_cases earlier : m < 2 * i
    · exact ih before m earlier
    · obtain rfl : i = m / 2 := by omega
      exact now _

/-! ## The size -/

/-- The description of a step is longer than its query. -/
theorem costsAtMost_follow (p : Party) (w : List Bool) (coin sent : Bool) (s : Party × Step) :
    (follow p w coin sent s).CostsAtMost (·.length + 1) (enc s).size := by
  obtain ⟨q, _ | _ | wires | _⟩ := s
  case ask =>
    have short := length_lt_size_enc wires
    have size : (enc (q, Step.ask wires)).size = (enc q).size + (3 + (3 + (1 + (enc wires).size + 1) + 1) + 1) + 1 := rfl
    rw [follow]
    split_ifs
    · exact ⟨by simp only [List.length_map]; omega, fun _ => trivial⟩
    · trivial
  all_goals trivial

theorem costsAtMost_replay (p : Party) (c : Str T) (t : List Bool) (i : ℕ) :
    (P.replay p c t i).CostsAtMost (·.length + 1) (enc (P.take i)).size := by
  induction i with
  | zero => trivial
  | succ i ih =>
    rw [replay, step, List.take_add_one]
    cases P[i]? with
    | none => exact (ih.bind (n := 0) fun _ => by simp [follow]).mono (by simp)
    | some s =>
      refine (ih.bind fun w => costsAtMost_follow p w _ _ s).mono ?_
      have := size_enc_append (P.take i) [s]
      rw [size_enc_cons] at this
      rw [Option.toList_some]
      omega

/-- The description is long enough to pay for two messages in each step. -/
theorem two_mul_length_le : 2 * P.length ≤ (enc P).size := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons s P ih =>
    have := (enc s).size_pos
    rw [size_enc_cons, List.length_cons]
    omega

/-- **A list of gates is a query protocol** whose size is at most the length of its description. For every oracle the two
have the same keys, and the same transcript up to some padding. -/
theorem exists_queryProtocol (P : CircuitProtocol) {T : ℕ} (large : codeLength P ≤ T) :
    ∃ (P' : QueryProtocol (List Bool) Bool (Str T)) (pad : List Bool → List Bool), P'.Within (·.length + 1) T ∧
      ∀ O, P'.outcome O = (P.run O).map fun r => ⟨pad r.transcript, r.key⟩ := by
  rw [codeLength_eq] at large
  have few := P.two_mul_length_le.trans large
  have cheap (p : Party) (c : Str T) (t : List Bool) (i : ℕ) : (P.replay p c t i).CostsAtMost (·.length + 1) T :=
    (P.costsAtMost_replay p c t i).mono ((size_enc_le_of_sublist (P.take_sublist i)).trans large)
  -- The messages are a function of the transcript, and this function does not depend on the oracle or the coins.
  let transcript (x : Oracle × (Party → Str T)) := (P.after x.1 x.2 P.length).transcript
  let messages (x : Oracle × (Party → Str T)) := (List.range (2 * P.length)).map (P.message x.1 x.2)
  obtain ⟨pad, pads⟩ := (Function.factorsThrough_iff (f := transcript) messages).1 fun _ _ same =>
    List.map_congr_left fun m mem => P.message_eq_of_transcript_eq same m (List.mem_range.1 mem)
  refine ⟨P.toQueryProtocol T, pad, ⟨few, fun c t => (cheap _ c t _).map _, fun p c t => (cheap p c t _).map _⟩, fun O => ?_⟩
  rw [P.run_eq_law O (T := T) (by omega), law_map]
  exact law_congr fun coins => (P.run_play O coins).trans (congrArg (Outcome.mk · _) (congrFun pads (O, coins)))

end CircuitProtocol
end OneWayActions
