import Shared.Complexity.Definitions.TuringMachine
import Shared.Complexity.Definitions.Encoding
import Shared.Complexity.Definitions.Circuit
import Shared.ProofSystems.Expansion
import Shared.ProofSystems.ParityResolution
import Shared.Cryptography.Definitions.Protocols

/-!
# Definitions

Turing machines, the codes of their inputs, circuits, CNFs and their variables, resolution over parities and two-party
protocols are those of the shared library. This file adds what is particular to the paper.
-/

namespace ParityInterpolation

open Complexity ProofSystems Cryptography

/-- The bound `2 ^ O(log⁸ S) · ℓ ^ O(1)`, with `c` for both constants. -/
def quasipoly (c S ℓ : ℕ) : ℕ := 2 ^ (c * S.log2 ^ 8) * (ℓ + 2) ^ c

/-! ## Refutations of `A(x, y) ∧ B(x, z)`

The variables are numbered from 0, and `x` consists of the first `n` of them. On a tape these numbers are written in unary.
This gives nothing away: `interpolation_with_names` in `Sanity.lean` is Theorem 1.1 for variables with any names, such as
numbers in binary. -/

/-- `A` and `B` share only the variables below `n`, and `lines` is a refutation of `A ∧ B` in resolution over parities. -/
structure Refutes (n : ℕ) (A B : CNF ℕ) (lines : List (LinearClause ℕ)) : Prop where
  shared : ∀ v ∈ A.vars ∩ B.vars, v < n
  refutation : ParityResolution.Refutation (CNF.toLinear (A ++ B)) lines

/-- `Φ` has a solution in which the first `n` variables have the values `x`. -/
def SatisfiableAt {n : ℕ} (Φ : CNF ℕ) (x : Fin n → Bool) : Prop :=
  ∃ a : ℕ → Bool, (∀ i : Fin n, a i = x i) ∧ Φ.Holds a

/-! ## Games

Alice, the paper's player 1, is `true`. Bob, its player 0, is `false`. -/

/-- What there is to know about a position: who has won, or else who is to move and where. The two moves may be equal. -/
inductive Node (V : Type)
  | terminal (winner : Bool)
  | move (owner : Bool) (left right : V)

variable {V : Type}

/-- The player who has won or is to move. -/
def Node.player : Node V → Bool
  | terminal winner => winner
  | move owner _ _ => owner

/-- The positions to which one can move. -/
def Node.children : Node V → List V
  | terminal _ => []
  | move _ left right => [left, right]

/-- A node is written as its player and the list of its children. -/
instance [Coded V] : Coded (Node V) := .comap (fun a => (a.player, a.children)) <| by
  rintro (_ | _) (_ | _) <;> simp [Node.player, Node.children]

/-- A game is a finite directed acyclic graph with a root (Definition 5.3). Its positions have names in `V`. -/
structure Game (V : Type) where
  positions : Finset V
  root : V
  node : V → Node V
  root_mem : root ∈ positions
  children_mem : ∀ p ∈ positions, ∀ q ∈ (node p).children, q ∈ positions
  acyclic : ∀ p ∈ positions, ¬Relation.TransGen (fun p q => q ∈ (node p).children) p p

/-- A winning strategy for player `b` is a set of positions within which `b` can keep the play, and in which every
terminal is a win for `b`. -/
structure Game.WinningStrategy (G : Game V) (b : Bool) (S : Finset V) : Prop where
  subset : S ⊆ G.positions
  root : G.root ∈ S
  terminal : ∀ p ∈ S, ∀ winner, G.node p = .terminal winner → winner = b
  own : ∀ p ∈ S, ∀ l r, G.node p = .move b l r → l ∈ S ∨ r ∈ S
  other : ∀ p ∈ S, ∀ l r, G.node p = .move (!b) l r → l ∈ S ∧ r ∈ S

open Classical in
/-- The oracle of a game answers only questions about positions. -/
noncomputable def Game.oracle (G : Game V) (p : V) : Option (Node V) := if p ∈ G.positions then some (G.node p) else none

/-- **A machine with an oracle.** The machine is run on its input `x` and on the questions and answers `known` so far. It
prints either its output or its next question, and in the second case it is run again, from scratch.
`OutputsWith M O x y [] t` says that this ends with the output `y`, and that all the runs together take at most `t` steps.
(This is how the library's `OracleAlgorithm` works too. That notion is only for polynomial time, with questions that are
short compared with the input, whereas here the input does not bound the length of the names.) -/
inductive OutputsWith {X Y Q A : Type} [Coded X] [Coded Y] [Coded Q] [Coded A]
    (M : TuringMachine) (O : Q → Option A) (x : X) (y : Y) : List (Q × A) → ℕ → Prop
  | stop {known t} : M.Outputs (encode (x, known)) (encode (.inr y : Q ⊕ Y)) t → OutputsWith M O x y known t
  | ask {known q a t t'} : M.Outputs (encode (x, known)) (encode (.inl q : Q ⊕ Y)) t → O q = some a →
      OutputsWith M O x y (known ++ [(q, a)]) t' → OutputsWith M O x y known (t + t')

/-! ## Key exchange -/

variable {CoinsA CoinsB Message : Type}

/-- The two parties output the same bit for all coins. The distributions of the coins play no part. -/
def NeverErrs (P : Protocol CoinsA CoinsB Message Bool) : Prop :=
  ∀ a b, P.keyA a (P.transcript a b) = P.keyB b (P.transcript a b)

/-- A proof of agreement. The bits `x t` describe the transcript `t`. The CNF `A` has a solution whenever the first party
outputs 0, the CNF `B` has one whenever the second party outputs 1, and `lines` refutes `A ∧ B`. -/
structure ProvesAgreement (P : Protocol CoinsA CoinsB Message Bool) {n : ℕ} (x : List Message → Fin n → Bool)
    (A B : CNF ℕ) (lines : List (LinearClause ℕ)) : Prop where
  zero : ∀ a b, P.keyA a (P.transcript a b) = false → SatisfiableAt A (x (P.transcript a b))
  one : ∀ a b, P.keyB b (P.transcript a b) = true → SatisfiableAt B (x (P.transcript a b))
  refutes : Refutes n A B lines

end ParityInterpolation
