import EvaluationWithoutOT.Definitions.Model
import EvaluationWithoutOT.Background.Algorithms

/-!
# Records that make the views independent

Every attack in the paper makes up a *record*, given which the two views are nearly independent. The three notions below
differ in who can make the record, and when.

* `HasGrowingRecord`: an eavesdropper, while the protocol runs. This rules out a fair coin.
* `HasFinalRecord`: an eavesdropper, afterwards. This rules out key agreement.
* `HasInsiderRecord`: either party, afterwards. This rules out OT.

They are stated for *dialogues*, which are protocols with one query and one message in each move.
-/

noncomputable section
namespace EvaluationWithoutOT
open Cryptography (QueryAlg)

/-- Each party has a memory in `V`. In move `i`, the party `mover i` asks one query, learns from the answer and sends a
message in `M`. -/
structure Dialogue (Q R V M : Type) where
  start : Party → Law V
  mover : ℕ → Party
  ask : List M → V → Q
  learn : List M → V → R → V
  say : V → M

variable {Q R V M X Y Z : Type}

/-- The member of a pair that belongs to the party `p`. -/
def side (v : V × V) (p : Party) : V := if p then v.2 else v.1

namespace Dialogue

structure State (Q V M : Type) where
  messages : List M
  memory : Party → V
  /-- The queries of each party, the latest first. -/
  asked : Party → List Q

variable (D : Dialogue Q R V M)

def move (O : Q → R) (s : State Q V M) : State Q V M :=
  let p := D.mover s.messages.length
  let q := D.ask s.messages (s.memory p)
  let v := D.learn s.messages (s.memory p) (O q)
  ⟨s.messages ++ [D.say v], Function.update s.memory p v, Function.update s.asked p (q :: s.asked p)⟩

/-- The state after `i` moves, from the initial memories `v`. -/
def run (O : Q → R) (v : V × V) : ℕ → State Q V M
  | 0 => ⟨[], side v, fun _ => []⟩
  | i + 1 => D.move O (run O v i)

theorem length_messages (O : Q → R) (v : V × V) (i : ℕ) : (D.run O v i).messages.length = i := by
  induction i <;> simp [run, move, *]

/-- The two initial memories are independent. -/
def starts : Law (V × V) := (D.start alice).prod (D.start bob)

def AsksOnly (ok : Set Q) : Prop := ∀ l v, D.ask l v ∈ ok

/-- The joint law of a record and the two memories after `i` moves, when the oracle is drawn from `μ`. -/
def outcome (μ : Law (Q → R)) (i : ℕ) (record : State Q V M → (Q → R) → Z) : Law (Z × V × V) :=
  μ.bind fun O => D.starts.map fun v => (record (D.run O v i) O, (D.run O v i).memory alice, (D.run O v i).memory bob)

end Dialogue

/-- The last two components are independent given the first. -/
def IndepGiven (ρ : Law (Z × X × Y)) : Prop :=
  ∃ (π : Law Z) (α : Z → Law X) (β : Z → Law Y), ρ = π.bind fun z => ((α z).prod (β z)).map (z, ·)

/-- The same holds after a change of at most `δ` in statistical distance. -/
def NearlyIndepGiven (δ : ℝ) (ρ : Law (Z × X × Y)) : Prop := ∃ ideal, IndepGiven ideal ∧ Close δ ρ ideal

/-! In all three notions the dialogue asks queries from `ok` and has `t` moves, the attacker asks `q` queries from
`ok'`, and the error is `1 / (t + 1)`. -/

/-- Eve has a record after each message, from which `earlier` recovers her previous ones. -/
def HasGrowingRecord (μ : Law (Q → R)) (ok : Set Q) (t : ℕ) (ok' : Set Q) (q : ℕ) : Prop :=
  ∀ (V M : Type) (D : Dialogue Q R V M), D.AsksOnly ok →
    ∃ (Z : Type) (eve : List M → QueryAlg Q R Z) (earlier : ℕ → Z → Z), (∀ l, (eve l).AsksWithin ok' q) ∧
      (∀ l O i, l.length ≤ t → earlier i ((eve l).run O) = (eve (l.take i)).run O) ∧
      ∀ i ≤ t, NearlyIndepGiven (1 / (t + 1)) (D.outcome μ i fun s O => (eve s.messages).run O)

/-- Eve may use coins, and may make an unrelated record for each stopping point. -/
def HasFinalRecord (μ : Law (Q → R)) (ok : Set Q) (t : ℕ) (ok' : Set Q) (q : ℕ) : Prop :=
  ∀ (V M : Type) (D : Dialogue Q R V M), D.AsksOnly ok → ∀ i ≤ t,
    ∃ (Z : Type) (eve : Law (List M → QueryAlg Q R Z)), (∀ e ∈ eve.support, ∀ l, (e l).AsksWithin ok' q) ∧
      NearlyIndepGiven (1 / (t + 1)) (eve.bind fun e => D.outcome μ i fun s O => (e s.messages).run O)

/-- Each party may use the list of its own queries. The two may obtain different records, but with nearly the same
law. -/
def HasInsiderRecord (μ : Law (Q → R)) (ok : Set Q) (t : ℕ) (ok' : Set Q) (q : ℕ) : Prop :=
  ∀ (V M : Type) (D : Dialogue Q R V M), D.AsksOnly ok → ∀ i ≤ t,
    ∃ (Z : Type) (ideal : Law (Z × V × V)), IndepGiven ideal ∧ ∀ p : Party,
      ∃ A : Law (List M → List Q → QueryAlg Q R Z), (∀ a ∈ A.support, ∀ l l', (a l l').AsksWithin ok' q) ∧
        Close (1 / (t + 1)) (A.bind fun a => D.outcome μ i fun s O => (a s.messages (s.asked p)).run O) ideal

end EvaluationWithoutOT
