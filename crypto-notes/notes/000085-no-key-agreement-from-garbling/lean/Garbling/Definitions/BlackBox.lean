import Garbling.Definitions.Basic

/-!
# Fully black-box constructions of key agreement (Definition 7.2)

This is the notion of Reingold, Trevisan and Vadhan, for an arbitrary primitive. Since we prove that constructions do
not exist, every doubt is settled in their favour. The protocol and the reduction may compute without limit and may be
different for each security parameter; only the length of their calls is polynomial. The reduction's game and advice may
depend on the implementation and on the eavesdropper, and it has to work only for eavesdroppers that are nearly perfect
at all large security parameters.

Nothing says how often the keys must agree, because nothing needs to. If they seldom agree, then every function finds
Bob's key about as often as Alice does, and the reduction has to break the primitive unaided.
-/

noncomputable section
namespace Garbling
open Cryptography Filter

/-- A primitive says how its algorithms are called, which functions implement it correctly, and what its security games
are. -/
structure Primitive where
  /-- The name of an algorithm with its arguments. An implementation maps calls to strings. -/
  Call : Type
  /-- The number of bits that go into and come out of a call. -/
  cost : Call → ℕ
  Correct : (Call → List Bool) → Prop
  /-- A security game with all its parameters. -/
  Game : Type
  /-- The security parameter of a game. -/
  parameter : Game → ℕ
  /-- The length of all the parameters of a game. -/
  size : Game → ℕ
  /-- The advantage of an adversary, who receives a string and answers with one, against an implementation. -/
  advantage : (Call → List Bool) → (List Bool → Law (List Bool)) → Game → ℝ

/-- With some advice of polynomial length, the adversary has non-negligible advantage against the implementation `P`, in
some sequence of games of polynomial size. The adversary receives the game, the advice and the challenge. -/
def Primitive.BrokenBy (X : Primitive) (P : X.Call → List Bool)
    (adversary : X.Game → List Bool → List Bool → Law (List Bool)) : Prop :=
  ∃ c : ℕ, ∃ᶠ κ in atTop, ∃ game advice, X.parameter game = κ ∧ X.size game + advice.length ≤ κ ^ c ∧
    1 / (κ : ℝ) ^ c ≤ X.advantage P (adversary game advice) game

/-- A protocol whose secrets, messages and keys are strings. -/
abbrev StringProtocol (Q : Type) : Type := OracleProtocol Q (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- From the transcript, the function `eve` finds Bob's key as often as Alice does, up to `gap`. -/
def FindsKey {M K : Type} (run : Law (List M × K × K)) (eve : List M → K) (gap : ℝ) : Prop :=
  (run.pr fun (_, kA, kB) => kA = kB) - gap ≤ run.pr fun (tr, _, kB) => eve tr = kB

/-- A fully black-box construction of key agreement from the primitive `X`. -/
structure Construction (X : Primitive) where
  /-- The degree of all the polynomials below. -/
  degree : ℕ
  protocol : ℕ → StringProtocol X.Call
  protocol_cost : ∀ κ, ProtocolCost (protocol κ) X.cost ((κ + 2) ^ degree)
  messages_le : ∀ κ, (protocol κ).messages ≤ (κ + 2) ^ degree
  /-- Given a game, advice and a challenge, the reduction is a randomized algorithm that calls the implementation, and
  calls an eavesdropper on security parameters and transcripts of its choice. -/
  reduction : X.Game → List Bool → List Bool → Law (QueryAlg (X.Call ⊕ ℕ × List (List Bool)) (List Bool) (List Bool))
  /-- A call to the eavesdropper costs its security parameter. -/
  reduction_cost : ∀ game advice challenge, ∀ alg ∈ (reduction game advice challenge).support,
    alg.CostsAtMost (Sum.elim X.cost Prod.fst) ((X.size game + advice.length + 2) ^ degree)
  /-- For every implementation `P`, the reduction turns every function that finds the key into an attack on `P`. -/
  secure : ∀ P, X.Correct P → ∀ eve : ℕ → List (List Bool) → List Bool,
    (∀ᶠ κ in atTop, FindsKey (execution (protocol κ) P) (eve κ) (1 / (κ + 2 : ℝ) ^ degree)) →
      X.BrokenBy P fun game advice challenge =>
        (reduction game advice challenge).map (·.run (Sum.elim P (Function.uncurry eve)))

end Garbling
