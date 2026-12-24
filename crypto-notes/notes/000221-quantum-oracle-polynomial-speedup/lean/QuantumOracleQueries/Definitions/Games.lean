import Mathlib
import Shared.Cryptography.Definitions.Queries

/-!
# Eavesdroppers and their games

An eavesdropper is handed a classical input, has access to a random oracle, and must guess a secret bit.

A `Law α` is a probability distribution on `α`. If `μ` is one, then `μ.ex f` is the mean of `f`, `μ.pr E` is the
probability of an event and `μ.mass a` that of one outcome. `unif α` is the uniform distribution.
-/

noncomputable section
namespace QuantumOracleQueries
open Cryptography (QueryAlg)

/-- A string of `n` bits. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- An oracle with `2 ^ n` positions, each of which holds `m` bits. -/
abbrev Oracle (n m : ℕ) : Type := BitString n → BitString m

/-- An eavesdropper as a game sees it: the distribution of its guess, for each input of `S` bits and each oracle. -/
abbrev Eavesdropper (n m S : ℕ) : Type := BitString S → Oracle n m → Law Bool

/-- A game is the distribution of the input and the secret bit, given the oracle. They may depend on it in any way. -/
abbrev Game (n m S : ℕ) : Type := Oracle n m → Law (BitString S × Bool)

variable {n m S : ℕ}

/-- The probability that `A` guesses the secret bit when the oracle is random. -/
def Game.success (game : Game n m S) (A : Eavesdropper n m S) : ℝ :=
  (unif (Oracle n m)).ex fun H => (game H).ex fun (a, c) => (A a H).mass c

/-- The input and the secret bit are computed by a randomized algorithm with at most `q` classical queries. -/
def Game.IsClassical (game : Game n m S) (q : ℕ) : Prop :=
  ∃ honest : Law (QueryAlg (BitString n) (BitString m) (BitString S × Bool)),
    (∀ P ∈ honest.support, P.AtMost q) ∧ ∀ H, game H = honest.map (·.run H)

/-- `B` **`(ε, γ)`-simulates** `A`: for all but a fraction `γ` of the oracles, their acceptance probabilities are within
`ε` on every input. -/
def Simulates (ε γ : ℝ) (B A : Eavesdropper n m S) : Prop :=
  (unif (Oracle n m)).pr (fun H => ∃ a, ε < |(A a H).mass true - (B a H).mass true|) ≤ γ

end QuantumOracleQueries
