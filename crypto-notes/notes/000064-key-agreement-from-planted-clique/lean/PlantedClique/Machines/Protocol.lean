import PlantedClique.Machines.Coins
import Shared.Cryptography.Efficient
import Shared.Cryptography.PublicKey.Transcripts

/-!
# Two scripts as a protocol

In the shared library's protocols, which the statements use, a message is a string, the parties speak in turn, and they
keep no state. So each of our rounds becomes two messages, first Alice's and then Bob's. Before it speaks, a party
recomputes its state from its coins and from all that has been said.
-/

noncomputable section

namespace PlantedClique.Machines

open Complexity Cryptography

section

/-! ## Rounds as messages

The map `place` puts the bits of a message in a row. The `R` rounds are counted down, but the messages are counted up
from 0. So round `R - 1 - j` becomes Alice's message `2 j` and Bob's message `2 j + 1`. -/

variable {I S T : Type} {length coins : ℕ} (place : I ≃ Fin length) (R : ℕ)

/-- Message number `i`, if its sender says `said t` in round `t`. After the last round there are only zeros. -/
def asMessage (said : ℕ → I → Bool) (i : ℕ) : Str length := fun q =>
  if i < 2 * R ∧ said (R - 1 - i / 2) (place.symm q) then 1 else 0

/-- What the party of the given parity said in round `t`, according to the list `said` of messages. -/
def lookUp (said : List (Str length)) (parity t : ℕ) : I → Bool := fun i =>
  said.getD (2 * (R - 1 - t) + parity) (fun _ => 0) (place i) = 1

/-- Message number `i` of a transcript. -/
def Transcript.message (τ : Transcript I) (i : ℕ) : Str length :=
  asMessage place R (fun t j => if i % 2 = 0 then (τ t j).1 else (τ t j).2) i

/-- The first `n` messages of a transcript. -/
def Transcript.take (τ : Transcript I) (n : ℕ) : List (Str length) := (List.range n).map (τ.message place R)

/-- Message number `i` depends only on the round `t` that it belongs to. -/
theorem asMessage_congr {said said' : ℕ → I → Bool} {i : ℕ} (same : ∀ t < R, i / 2 = R - 1 - t → said t = said' t) :
    asMessage place R said i = asMessage place R said' i := by
  unfold asMessage
  by_cases lt : i < 2 * R
  · rw [same _ (by omega) (by omega)]
  · simp [lt]

/-- A round that is over can be looked up. -/
theorem lookUp_take (a b : ℕ → I → Bool) {t n : ℕ} (lt : t < R) (done : 2 * (R - t) ≤ n) :
    lookUp place R ((Transcript.ofRounds R a b).take place R n) 0 t = a t ∧
      lookUp place R ((Transcript.ofRounds R a b).take place R n) 1 t = b t := by
  have sent : 2 * (R - 1 - t) < n ∧ 2 * (R - 1 - t) + 1 < n ∧ R - 1 - t < R ∧ 2 * (R - 1 - t) + 1 < 2 * R := by omega
  have round : R - 1 - (R - 1 - t) = t := by omega
  simp [funext_iff, lookUp, Transcript.take, Transcript.message, asMessage, Transcript.ofRounds, sent, Nat.mul_add_div,
    round, lt]

/-- If the transcript can be read off Eve's view, then so can the messages. -/
theorem IsWiring.isProj_message {V : Type} [Bits V] {wires : V → Transcript I} (free : IsWiring wires) (n : ℕ) :
    IsProj fun v (i : Fin n) => (wires v).message place R i := by
  refine .pi fun i => .pi fun q => ?_
  simp only [Transcript.message, asMessage, ite_and]
  exact .ite _ (IsProj.ofBool (.ite _ (free _ _).fst (free _ _).snd)) (.const _)

/-! ## The protocol -/

/-- The next message of a party, after the messages `said`. Those of the other party have the parity `other`. -/
def Script.nextMessage (A : Script I S Bool) (other : ℕ) (said : List (Str length)) : Str length :=
  asMessage place R (fun t => A.say t (A.replay R (lookUp place R said other) (t + 1))) said.length

/-- The key of a party, after all the messages. -/
def Script.key (A : Script I S Bool) (other : ℕ) (said : List (Str length)) : F2 :=
  F2.ofBool (A.output (A.replay R (lookUp place R said other) 0))

variable (hers : Str coins → Script I S Bool) (his : Str coins → Script I T Bool) (messages : ℕ)

/-- The protocol with a given number of messages, in which each party follows the script that belongs to its coins. -/
@[reducible] def toProtocol : Protocol (Str coins) (Str coins) (Str length) F2 where
  secretA := unif _
  secretB := unif _
  messages := messages
  sayA ρ := (hers ρ).nextMessage place R 1
  sayB σ := (his σ).nextMessage place R 0
  keyA ρ := (hers ρ).key place R 1
  keyB σ := (his σ).key place R 0

/-- As long as the messages have been those of the two scripts, both parties recompute their states correctly. -/
theorem replay_take (A : Script I S Bool) (B : Script I T Bool) {k n : ℕ} (le : k ≤ R) (done : 2 * (R - k) ≤ n) :
    A.replay R (lookUp place R ((A.play B R).1.take place R n) 1) k = A.state B R k ∧
      B.replay R (lookUp place R ((A.play B R).1.take place R n) 0) k = B.state A R k :=
  ⟨A.replay_eq_state B le fun _ _ lt => (lookUp_take place R _ _ lt (by omega)).2,
    B.replay_eq_state A le fun _ _ lt => (lookUp_take place R _ _ lt (by omega)).1⟩

/-- So the next message is that of the scripts too. -/
theorem next_toProtocol (ρ σ : Str coins) (n : ℕ) :
    (toProtocol place R hers his messages).next ρ σ (((hers ρ).play (his σ) R).1.take place R n) =
      ((hers ρ).play (his σ) R).1.message place R n := by
  have count (τ : Transcript I) : (τ.take place R n).length = n := by simp [Transcript.take]
  simp only [Protocol.next, Script.nextMessage, Transcript.message, count]
  split_ifs <;> refine asMessage_congr place R fun t lt round => ?_
  all_goals
    simp only [replay_take place R (hers ρ) (his σ) (k := t + 1) (n := n) lt (by omega)]
    simp only [Script.play, Transcript.ofRounds, ite_eq_left lt, Script.said]

/-- With two messages for each round, the protocol is the conversation of the two scripts. -/
theorem outcome_toProtocol (enough : 2 * R ≤ messages) : (toProtocol place R hers his messages).outcome =
    ((unif _).bind fun ρ => (unif _).map fun σ => (hers ρ).play (his σ) R).map fun (τ, a, b) =>
      (fun i : Fin messages => τ.message place R i, F2.ofBool a, F2.ofBool b) := by
  have history (ρ σ : Str coins) (n : ℕ) :
      (toProtocol place R hers his messages).history ρ σ n = ((hers ρ).play (his σ) R).1.take place R n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Protocol.history, ih, next_toProtocol]; simp [Transcript.take, List.range_succ]
  unfold Protocol.outcome Protocol.view Protocol.transcript
  simp only [history, next_toProtocol, Script.key, replay_take place R _ _ R.zero_le enough]
  rfl

end

/-! ## Its running time -/

variable {α : Type} {e : α → Tree} {I S : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)] [∀ a, Coded (S a)]
  {R coins length : α → ℕ} {place : ∀ a, I a ≃ Fin (length a)}

/-- A machine that can list the positions in a message can also number them. -/
theorem exists_place (positions : Listed e I) : ∃ (length : α → ℕ) (place : ∀ a, I a ≃ Fin (length a)),
    PTime e length ∧ (PTime e fun a i => place a i) ∧ PTime e fun a q => (place a).symm q := by
  have := fun a => Fintype.ofFinite (I a)
  obtain ⟨place, computed⟩ := positions.exists_equivFin
  exact ⟨_, place, by ptime, computed⟩

/-- Recomputing a state takes polynomial time, since all states are short. So do a message and a key. -/
theorem Script.Efficient.ptime_message_and_key {A : ∀ a, Script (I a) (S a) Bool} {said : ∀ a, List (Str (length a))}
    (hA : Script.Efficient e A) (hR : PTime e R) (hplace : PTime e fun a i => place a i)
    (hplace' : PTime e fun a q => (place a).symm q) (hsaid : PTime e said) (other : ℕ) :
    (PTime e fun a => (A a).nextMessage (place a) (R a) other (said a)) ∧
      PTime e fun a => (A a).key (place a) (R a) other (said a) := by
  have := hplace.listed
  have := hplace'.listed
  have := hplace.unlam
  have := hplace'.unlam
  cases hA
  unfold Script.nextMessage Script.key Script.replay asMessage lookUp countdown F2.ofBool
  constructor <;> ptime

/-- The same, for a party that is given its coins and the messages. -/
theorem EfficientFromCoins.message_and_key [Coded α] {script : ∀ a, Str (coins a) → Script (I a) (S a) Bool}
    (h : EfficientFromCoins enc script) (hR : PTime enc R) (hplace : PTime enc fun a i => place a i)
    (hplace' : PTime enc fun a q => (place a).symm q) (other : ℕ) :
    (Efficient fun a => Function.uncurry fun ρ => (script a ρ).nextMessage (place a) (R a) other) ∧
      Efficient fun a => Function.uncurry fun ρ => (script a ρ).key (place a) (R a) other := by
  have given :=
    h.pull (e' := ext enc fun a => Str (coins a) × List (Str (length a))) (fun ⟨a, ρ, _⟩ => ⟨a, ρ⟩) (by ptree)
  simp only [efficient_iff]
  exact given.ptime_message_and_key (place := (place ·.1)) hR.weaken hplace.weaken hplace'.weaken PTime.var.snd other

end PlantedClique.Machines
