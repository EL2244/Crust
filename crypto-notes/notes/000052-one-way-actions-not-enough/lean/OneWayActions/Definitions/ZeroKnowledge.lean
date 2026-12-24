import OneWayActions.Definitions.Oracles
import Shared.Cryptography.Definitions.ZeroKnowledge

/-!
# NP and statistical zero knowledge, relative to an oracle

Verifiers, provers and views are those of the shared library.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

/-- For each `n`, a relation between instances and witnesses of fixed lengths. -/
structure WitnessRelation where
  (instanceLength witnessLength : ℕ → ℕ)
  holds : ∀ n, Str (instanceLength n) × Str (witnessLength n) → Bool

/-- The pairs `(1ⁿ, x)` such that `x` has a witness. -/
def WitnessRelation.language (R : WitnessRelation) : Set (Σ n, Str (R.instanceLength n)) :=
  {x | ∃ w, R.holds x.1 (x.2, w)}

namespace Oracle
variable (O : Oracle) {α : Type} [Coded α]

/-- Witnesses are short and can be checked in polynomial time, so that the language is in NP relative to the oracle. -/
structure Checks (R : WitnessRelation) : Prop where
  instanceLength : PolyTime R.instanceLength
  witnessLength : PolyTime R.witnessLength
  holds : O.Efficient R.holds

/-- The prover `P` reveals nothing about members of `L`. Let an efficient verifier, who has some auxiliary input, use any
`coins` and `ask` any questions in place of those of `V`. Then an efficient simulator produces its view, up to a
negligible statistical distance. -/
def IsZeroKnowledge (L : Set α) (V : α → Verifier) (P : ∀ x, (V x).Prover) : Prop :=
  ∀ (coins : α × List Bool → ℕ) (ask : ∀ p, Str (coins p) × (V p.1).Conversation → Str (V p.1).questionLength),
    PolyTime coins → O.Efficient ask →
    let cheat (p : α × List Bool) : Verifier := { V p.1 with coins := coins p, ask := ask p, accepts := fun _ => true }
    ∃ (simulator : ∀ p, Law (cheat p).View) (ε : ℕ → ℝ), O.Draws simulator ∧ Negligible ε ∧
      ∀ x ∈ L, ∀ aux, statDist (simulator (x, aux)) ((cheat (x, aux)).view (P x)) ≤ ε (codeLength x)

/-- The verifier `V` and the prover `P` form a statistical zero-knowledge proof for `L`. -/
structure IsZeroKnowledgeProof (L : Set α) (V : α → Verifier) (P : ∀ x, (V x).Prover) : Prop where
  sizes : PolyTime fun x => ((V x).coins, (V x).rounds, (V x).questionLength, (V x).answerLength)
  ask : O.Efficient fun x => (V x).ask
  accepts : O.Efficient fun x => (V x).accepts
  complete : ∀ x ∈ L, 2 / 3 ≤ (V x).acceptance (P x)
  sound : ∀ x ∉ L, ∀ cheat, (V x).acceptance cheat ≤ 1 / 3
  zeroKnowledge : O.IsZeroKnowledge L V P

/-- The language is in SZK relative to the oracle. -/
def InSZK (L : Set α) : Prop := ∃ V P, O.IsZeroKnowledgeProof L V P

end Oracle
end OneWayActions
