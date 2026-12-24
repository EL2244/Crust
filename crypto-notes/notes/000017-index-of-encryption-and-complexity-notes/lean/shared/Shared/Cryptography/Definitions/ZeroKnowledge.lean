import Shared.Complexity.Definitions.Promise
import Shared.Cryptography.Definitions.Algorithms

/-!
# Interactive proofs and statistical zero knowledge

The class SZK is defined as in Sahai and Vadhan, *A complete problem for statistical zero knowledge*: the verifier's coins
are private, and it is the honest verifier's view that has to be simulated. Asking the same for cheating verifiers gives the same
class, by a theorem of Goldreich, Sahai and Vadhan.
-/

noncomputable section
namespace Cryptography
open Complexity

/-- A verifier, on one instance. It tosses its coins in private. In each round it asks a question and receives an answer,
and at the end it accepts or rejects. Every step is a function of the coins and of the conversation so far. -/
structure Verifier where
  (coins rounds questionLength answerLength : ℕ)
  ask : Str coins × List (Str questionLength × Str answerLength) → Str questionLength
  accepts : Str coins × List (Str questionLength × Str answerLength) → Bool

namespace Verifier
variable (V : Verifier)

/-- The questions and answers so far. -/
abbrev Conversation : Type := List (Str V.questionLength × Str V.answerLength)

/-- All that the verifier sees: its coins and the conversation. -/
abbrev View : Type := Str V.coins × V.Conversation

/-- A prover draws its answer from a law that depends, in any way at all, on the conversation and on the new question. -/
abbrev Prover : Type := V.Conversation → Str V.questionLength → Law (Str V.answerLength)

/-- The verifier's view after `i` rounds with the prover `P`. -/
def viewAfter (P : V.Prover) : ℕ → Law V.View
  | 0 => law fun r => (r, [])
  | i + 1 => (viewAfter P i).bind fun v => (P v.2 (V.ask v)).map fun a => (v.1, v.2 ++ [(V.ask v, a)])

/-- The verifier's view at the end. -/
def view (P : V.Prover) : Law V.View := V.viewAfter P V.rounds

/-- The probability that the prover `P` makes the verifier accept. -/
def acceptance (P : V.Prover) : ℝ := (V.view P).pr fun v => V.accepts v

/-- One machine runs the verifier `V x` on every instance `x`, in polynomial time. The four numbers are polynomially
bounded, since they are computed in unary. -/
structure IsEfficient {α : Type} [Coded α] (V : α → Verifier) : Prop where
  coins : PolyTime fun x => (V x).coins
  rounds : PolyTime fun x => (V x).rounds
  questionLength : PolyTime fun x => (V x).questionLength
  answerLength : PolyTime fun x => (V x).answerLength
  ask : Efficient fun x => (V x).ask
  accepts : Efficient fun x => (V x).accepts

end Verifier

variable {α : Type} [Coded α]

/-- The verifier `V` and the prover `P` form an interactive proof for the problem `A`, with error at most `1 / 3`. -/
structure IsInteractiveProof (A : PromiseProblem α) (V : α → Verifier) (P : ∀ x, (V x).Prover) : Prop where
  efficient : Verifier.IsEfficient V
  complete : ∀ x ∈ A.yes, 2 / 3 ≤ (V x).acceptance (P x)
  sound : ∀ x ∈ A.no, ∀ cheat : (V x).Prover, (V x).acceptance cheat ≤ 1 / 3

/-- On yes-instances, a simulator that runs in polynomial time and has no prover to talk to produces the verifier's view, up
to a statistical distance that is negligible in the length of the instance. -/
def IsHonestVerifierZeroKnowledge (A : PromiseProblem α) (V : α → Verifier) (P : ∀ x, (V x).Prover) : Prop :=
  ∃ (simulator : ∀ x, Law (V x).View) (ε : ℕ → ℝ), Samplable simulator ∧ Negligible ε ∧
    ∀ x ∈ A.yes, statDist (simulator x) ((V x).view (P x)) ≤ ε (codeLength x)

/-- **SZK**: the problem has an interactive proof that is statistical zero knowledge for the honest verifier. -/
def _root_.Complexity.PromiseProblem.InSZK (A : PromiseProblem α) : Prop :=
  ∃ V P, IsInteractiveProof A V P ∧ IsHonestVerifierZeroKnowledge A V P

end Cryptography
