import OneWayActions.Definitions.KeyAgreement
import Shared.Probability.Basic
import Shared.Cryptography.Ideal.Simulation

/-!
# Protocols in which only queries count

The attack pays no attention to how long the parties compute. So the proof works with protocols whose steps are arbitrary
decision trees. `Models/CircuitProtocols` puts a list of gates into this form.
-/

noncomputable section
namespace OneWayActions
open Cryptography

/-- A protocol with queries in `Q` and answers in `R`, in which each party has uniform coins in `C`. The parties send one
bit in turn, starting with Alice. Every step is computed from the party's coins and the messages so far. -/
structure QueryProtocol (Q R C : Type) where
  messages : ℕ
  say : C → List Bool → QueryAlg Q R Bool
  key : Party → C → List Bool → QueryAlg Q R Bool

/-- The result of a run. -/
structure Outcome where
  transcript : List Bool
  key : Party → Bool

/-- The party that sends message number `i`. -/
def speaker (i : ℕ) : Party := if i % 2 = 0 then alice else bob

namespace QueryProtocol
variable {Q R Q' R' C : Type} (P : QueryProtocol Q R C)

/-- The first `i` messages. -/
def talk (coins : Party → C) : ℕ → QueryAlg Q R (List Bool)
  | 0 => .ret []
  | i + 1 => (talk coins i).bind fun t => (P.say (coins (speaker i)) t).map fun b => t ++ [b]

/-- A whole run, as one algorithm. -/
def play (coins : Party → C) : QueryAlg Q R Outcome :=
  (P.talk coins P.messages).bind fun t => (P.key alice (coins alice) t).bind fun a =>
    (P.key bob (coins bob) t).map fun b => ⟨t, fun p => if p = alice then a else b⟩

/-- The law of the result, when the oracle is `O`. -/
def outcome [Finite C] [Nonempty C] (O : Q → R) : Law Outcome := law fun coins => (P.play coins).run O

/-- The probability that the keys differ. -/
def error [Finite C] [Nonempty C] (O : Q → R) : ℝ := (P.outcome O).pr fun o => o.key alice ≠ o.key bob

/-- There are at most `T` messages, and the queries of each step cost at most `T` in all. -/
structure Within (cost : Q → ℕ) (T : ℕ) : Prop where
  messages : P.messages ≤ T
  say : ∀ c t, (P.say c t).CostsAtMost cost T
  key : ∀ p c t, (P.key p c t).CostsAtMost cost T

/-- The protocol in which each query `q` is answered by the algorithm `f q`. -/
def subst (f : Q → QueryAlg Q' R' R) : QueryProtocol Q' R' C :=
  ⟨P.messages, fun c t => (P.say c t).subst f, fun p c t => (P.key p c t).subst f⟩

theorem run_talk_subst (f : Q → QueryAlg Q' R' R) (O : Q' → R') (coins : Party → C) (i : ℕ) :
    ((P.subst f).talk coins i).run O = (P.talk coins i).run fun q => (f q).run O := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [talk, QueryAlg.run_bind, QueryAlg.run_map, ih]; simp [subst]

@[simp] theorem run_play_subst (f : Q → QueryAlg Q' R' R) (O : Q' → R') (coins : Party → C) :
    ((P.subst f).play coins).run O = (P.play coins).run fun q => (f q).run O := by
  simp only [play, QueryAlg.run_bind, QueryAlg.run_map, run_talk_subst]
  simp [subst]

@[simp] theorem outcome_subst [Finite C] [Nonempty C] (f : Q → QueryAlg Q' R' R) (O : Q' → R') :
    (P.subst f).outcome O = P.outcome fun q => (f q).run O := by
  simp [outcome]

variable {P} {cost : Q → ℕ} {T : ℕ}

theorem Within.talk (h : P.Within cost T) (coins : Party → C) (i : ℕ) : (P.talk coins i).CostsAtMost cost (i * T) := by
  induction i with
  | zero => trivial
  | succ i ih => exact Nat.succ_mul i T ▸ ih.bind fun t => (h.say _ t).map _

theorem Within.play (h : P.Within cost T) (coins : Party → C) : (P.play coins).CostsAtMost cost ((T + 2) * T) :=
  ((h.talk coins _).bind fun t => (h.key _ _ t).bind fun _ => (h.key _ _ t).map _).mono <| by
    have := Nat.mul_le_mul_right T h.messages
    rw [Nat.add_mul]
    omega

end QueryProtocol
end OneWayActions
