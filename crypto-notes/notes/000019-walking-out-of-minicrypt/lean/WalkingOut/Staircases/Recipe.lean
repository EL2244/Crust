import WalkingOut.Runs.Conversation
import WalkingOut.Staircases.SignedCancellation

/-!
# The transcripts of Stop, Relay and Read

The walk on a staircase and the computational walk of Section 10 differ only in how Bob makes his three kinds of
request, how Alice answers, and how he reads. We call these choices a *recipe*, and work out once what the distributions
in Lemma 9.2 are.

The point to take away is that `Stop_i`, `Stop_(i+1)` and `Relay_(i+1)` differ in just one request, that of round
`i + 1`. There are `L = m + 1` rounds, and so `m` steps at which Bob can relay.
-/

noncomputable section
namespace WalkingOut
open Function

/-- The ingredients of a run, for Alice's coins in `A` and Bob's in `B`. -/
structure Recipe (m : ℕ) (A B Q R : Type) where
  /-- The request of round `t` while Bob is on his way down. -/
  stair : B → Fin (m + 1) → Q
  /-- The request that he makes from Alice's last answer. -/
  relay : B → Fin (m + 1) → R → Q
  /-- The request once he has stopped. -/
  top : B → Fin (m + 1) → Q
  /-- Alice's answer, given her bit. -/
  answer : Bool → A → Fin (m + 1) → Q → R
  /-- What he reads from her answer to the last stair. -/
  test : B → R → Bool
  /-- What he would relay before her first answer. It is never sent. -/
  unused : Q

/-- No plan relays in round 0. -/
theorem StairPlan.strategy_ne_relay_zero {L : ℕ} (plan : StairPlan L) : plan.strategy ≠ .relay 0 := fun first => by
  have listed := first ▸ plan.strategy_mem
  simpa using mem_stopsAndRelays (List.mem_of_ne_of_mem (by simp) listed)

/-- In a given round, a strategy makes one of the three kinds of request. -/
theorem Strategy.sends_cases (s : Strategy) (Q : Type) (t : ℕ) : (∀ x y z : Q, s.sends t x y z = x) ∨
    (s = .relay t ∧ ∀ x y z : Q, s.sends t x y z = y) ∨ ∀ x y z : Q, s.sends t x y z = z := by
  cases s <;> simp only [sends] <;> grind

/-- So what Bob would relay matters only in the round in which he does. -/
theorem Strategy.sends_congr {s : Strategy} {Q : Type} {t : ℕ} {x y y' z : Q} (same : s = .relay t → y = y') :
    s.sends t x y z = s.sends t x y' z := by
  obtain sends | ⟨relays, sends⟩ | sends := s.sends_cases Q t <;> simp only [sends]
  exact same relays

namespace Recipe
variable {m : ℕ} {A B Q R : Type} (P : Recipe m A B Q R)

/-- The run in which Bob follows a plan with these ingredients. -/
def conversation : Conversation (m + 1) A (StairPlan (m + 1) × B) Unit Q R where
  opening _ := ()
  request t := fun ((plan, b), e) => plan.strategy.sends t (P.stair b t) (e.elim P.unused (P.relay b t)) (P.top b t)
  answer t := fun ((a, coins), _, y) => P.answer a coins t y
  guess := fun ((plan, b), e) => plan.strategy.guess (e.any (P.test b))

/-! ## The run without recursion

Here `ω` is the pair of Alice's coins and Bob's. He relays only an answer to one of his own stairs, so every request can
be written down directly. -/

/-- The transcript with the requests `y`. -/
def transcript (a : Bool) (coins : A) (y : Fin (m + 1) → Q) : Transcript (m + 1) Unit Q R :=
  ((), fun t => (y t, P.answer a coins t (y t)))

/-- Alice's answer to stair `t`. -/
def reply (a : Bool) (ω : A × B) (t : Fin (m + 1)) : R := P.answer a ω.1 t (P.stair ω.2 t)

/-- The transcript of the strategy `s`. -/
def view (a : Bool) (s : Strategy) (ω : A × B) : Transcript (m + 1) Unit Q R :=
  P.transcript a ω.1 fun t => s.sends t (P.stair ω.2 t) (P.relay ω.2 t (P.reply a ω (before t))) (P.top ω.2 t)

/-- The guess of Read. -/
def reading (a : Bool) (ω : A × B) : Bool := P.test ω.2 (P.reply a ω (.last m))

theorem view_read (a : Bool) (ω : A × B) : P.view a .read ω = P.view a (.stop m) ω :=
  congrArg (P.transcript a ω.1) (funext fun t => (ite_eq_left t.is_le).symm)

theorem view_play (a : Bool) (plan : StairPlan (m + 1)) (ω : A × B) :
    (P.conversation.play (a, ω.1) (plan, ω.2)).view = P.view a plan.strategy ω := by
  refine P.conversation.view_eq _ _ _ (fun t first => ?first) fun t later => ?later
  case first => exact Strategy.sends_congr fun relays => (plan.strategy_ne_relay_zero (first ▸ relays)).elim
  case later =>
    -- In the round before a relay, Bob has sent a stair.
    refine Strategy.sends_congr fun relays => ?_
    have earlier : (before t).val < t := Nat.sub_one_lt later
    simp only [relays, Strategy.sends, ite_eq_left earlier]
    rfl

/-- These formulas give the transcript and the guess of the conversation. -/
theorem play_eq (a : Bool) (plan : StairPlan (m + 1)) (ω : A × B) :
    P.conversation.play (a, ω.1) (plan, ω.2) = ⟨P.view a plan.strategy ω, a, plan.strategy.guess (P.reading a ω)⟩ := by
  refine Outcome.ext (P.view_play a plan ω) rfl ?_
  rw [P.conversation.guess_eq _ _ (.last m) rfl, view_play]
  dsimp only [conversation]
  cases plan.strategy <;> rfl

/-! ## The distributions of Lemma 9.2 -/

/-- The requests of `Stop_i`. -/
def stopAt (i : ℕ) (b : B) (t : Fin (m + 1)) : Q := if t.val ≤ i then P.stair b t else P.top b t

/-- The transcript of `Stop_i`, except that the request of round `i + 1` is `y`. -/
def stopBut (a : Bool) (i : Fin m) (ω : A × B) (y : Q) : Transcript (m + 1) Unit Q R :=
  P.transcript a ω.1 (update (P.stopAt i ω.2) i.succ y)

/-- Of Bob's coins, that transcript uses only the stairs up to round `i` and the requests after round `i + 1`. -/
theorem stopBut_congr {i : Fin m} {b b' : B} (stairs : ∀ t : Fin (m + 1), t.val ≤ i → P.stair b' t = P.stair b t)
    (tops : ∀ t : Fin (m + 1), i + 1 < t.val → P.top b' t = P.top b t) (a : Bool) (coins : A) (y : Q) :
    P.stopBut a i (coins, b') y = P.stopBut a i (coins, b) y := by
  refine congrArg (P.transcript a coins) (update_eq_iff.2 ⟨by simp, fun t other => ?_⟩)
  have : t.val ≠ i + 1 := Fin.val_ne_of_ne other
  rw [update_of_ne other]
  exact ite_congr rfl (stairs t) fun _ => tops t (by omega)

variable [Finite A] [Nonempty A] [Finite B] [Nonempty B]

/-- The distribution of the transcript under each strategy. -/
def behavior : Behavior (Transcript (m + 1) Unit Q R) where
  stop j a := law (P.view a (.stop j))
  relay j a := law (P.view a (.relay j))
  read a := law fun ω => (P.view a .read ω, P.reading a ω)

/-- The conversation is a run in the sense of Lemma 9.2. -/
theorem run_eq : P.conversation.run = P.behavior.run (m + 1) := by
  -- Draw Alice's bit and Bob's plan first, and the other coins afterwards.
  let reorder : Bool × StairPlan (m + 1) × A × B ≃ (Bool × A) × StairPlan (m + 1) × B :=
    { toFun := fun (a, plan, ω) => ((a, ω.1), plan, ω.2), invFun := fun ((a, coins), plan, b) => (a, plan, coins, b) }
  rw [Conversation.run, ← law_equiv reorder, law_prod]
  refine Law.bind_congr _ fun a => (law_prod _).trans (Law.bind_congr _ fun plan => ?_)
  refine (law_congr (P.play_eq a plan)).trans ?_
  cases plan.strategy <;> rfl

theorem stop_eq (j : ℕ) (a : Bool) :
    P.behavior.stop j a = law fun ω : A × B => P.transcript a ω.1 (P.stopAt j ω.2) := rfl

/-- In round `i + 1`, `Stop_i` sends a copy of the top. -/
theorem stop_above (i : Fin m) (a : Bool) :
    P.behavior.stop i a = law fun ω : A × B => P.stopBut a i ω (P.top ω.2 i.succ) :=
  law_congr fun ω => congrArg (P.transcript a ω.1) (eq_update_iff.2 ⟨ite_eq_right (Nat.not_succ_le_self i), fun _ _ => rfl⟩)

/-- `Stop_(i+1)` sends the next stair. -/
theorem stop_below (i : Fin m) (a : Bool) :
    P.behavior.stop (i + 1) a = law fun ω : A × B => P.stopBut a i ω (P.stair ω.2 i.succ) := by
  refine law_congr fun ω => congrArg (P.transcript a ω.1) (eq_update_iff.2 ⟨ite_eq_left le_rfl, fun t other => ?_⟩)
  have : t.val ≠ i + 1 := Fin.val_ne_of_ne other
  exact if_congr (by omega) rfl rfl

/-- `Relay_(i+1)` sends what Bob makes of Alice's answer to stair `i`. -/
theorem relay_eq (i : Fin m) (a : Bool) : P.behavior.relay (i + 1) a =
    law fun ω : A × B => P.stopBut a i ω (P.relay ω.2 i.succ (P.reply a ω i.castSucc)) := by
  refine law_congr fun ω => congrArg (P.transcript a ω.1)
    (eq_update_iff.2 ⟨(ite_eq_right (Nat.lt_irrefl _)).trans (ite_eq_left rfl), fun t other => ?_⟩)
  have : t.val ≠ i + 1 := Fin.val_ne_of_ne other
  exact if_congr (by omega) rfl (ite_eq_right this)

theorem readPlaysStop : P.behavior.ReadPlaysStop m := fun a => law_congr (P.view_read a)

theorem misread_eq (a : Bool) : P.behavior.misread a = (unif (A × B)).pr fun ω => P.reading a ω ≠ a := rfl

end Recipe
end WalkingOut
