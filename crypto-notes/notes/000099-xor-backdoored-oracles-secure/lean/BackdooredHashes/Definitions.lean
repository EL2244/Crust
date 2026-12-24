import Shared.Cryptography.Definitions.Indifferentiability

/-!
# The backdoored random-oracle model

Sections 4.1 and 9 of the paper. Three notions come from the shared library.

* A `Law α` is a probability distribution on `α` with finite support. Its probabilities are `pr` and its expectations
  `ex`, and `unif α` is uniform. `Law.equivPMF` identifies these laws with Mathlib's finitely supported `PMF`s.
* A `QueryAlg Q R α` is a deterministic, computationally unbounded algorithm with an oracle from `Q` to `R`, that is, a
  decision tree. A randomized algorithm is a law of such trees. Two oracles are given together as `Sum.map f g`.
* A `Simulator Q R X Y` is a randomized, stateful, computationally unbounded algorithm that answers queries in `Q` with
  the help of an oracle from `X` to `Y`. In `S.run`, it does not see the distinguisher's own queries to that oracle.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography

/-! ## Two hash functions and their backdoors -/

/-- Bits. Addition is XOR. -/
abbrev Bit := ZMod 2

/-- Strings of `m` bits. -/
abbrev Word (m : ℕ) := Fin m → Bit

/-- The table of a hash function with `N` inputs and `m`-bit outputs. -/
abbrev Table (N m : ℕ) := Fin N → Word m

variable {N m : ℕ}

/-- The XOR of the two hash functions `H 0` and `H 1`. -/
def xorCombiner (H : Fin 2 → Table N m) : Table N m := H 0 + H 1

/-- A query to one of the two hash functions, or to one of their backdoors. -/
inductive Query (N m : ℕ)
  /-- Evaluate hash function `i` at `a`. -/
  | hash (i : Fin 2) (a : Fin N)
  /-- Ask backdoor `i` for the value of an arbitrary function `f` on its whole table. -/
  | backdoor (i : Fin 2) (ℓ : ℕ) (f : Table N m → Word ℓ)

/-- The true answers to these queries. -/
def oracles (H : Fin 2 → Table N m) : Query N m → List Bit
  | .hash i a => List.ofFn (H i a)
  | .backdoor i _ f => List.ofFn (f (H i))

/-- The number of bits in the answer to a query. -/
def Query.bits : Query N m → ℕ
  | .hash _ _ => m
  | .backdoor _ ℓ _ => ℓ

/-! ## Indifferentiability -/

/-- A deterministic distinguisher. It makes construction queries (on the left), and queries to the hash functions and
their backdoors (on the right), in any order. -/
abbrev Test (N m : ℕ) := QueryAlg (Fin N ⊕ Query N m) (Word m ⊕ List Bit) Bool

/-- A randomized distinguisher. -/
abbrev Distinguisher (N m : ℕ) := Law (Test N m)

/-- A simulator plays the two hash functions and their backdoors, with the help of a random oracle. -/
abbrev BackdoorSimulator (N m : ℕ) := Simulator (Query N m) (List Bit) (Fin N) (Word m)

/-- The probability that `D` accepts in the real world, where the hash functions are independent and uniform, and the
construction oracle is their XOR. -/
def realWorld (D : Distinguisher N m) : ℝ :=
  D.ex fun d => (unif (Fin 2 → Table N m)).pr fun H => d.run (Sum.map (xorCombiner H) (oracles H)) = true

/-- The probability that `D` accepts in the ideal world, where the construction oracle is a random oracle, and `S`
answers the other queries. -/
def idealWorld (S : BackdoorSimulator N m) (D : Distinguisher N m) : ℝ :=
  D.ex fun d => (unif (Table N m)).ex fun RO => S.init.pr fun coins => S.run RO d coins = true

/-- The advantage of `D` against `S`. -/
def advantage (S : BackdoorSimulator N m) (D : Distinguisher N m) : ℝ := |realWorld D - idealWorld S D|

/-- However its queries are answered, `D` receives at most `q` bits from all its oracles together. -/
def ReceivesAtMost (D : Distinguisher N m) (q : ℕ) : Prop :=
  ∀ d ∈ D.support, d.CostsAtMost (Sum.elim (fun _ => m) Query.bits) q

/-- In every execution against `D`, the simulator makes at most `T` queries in all. -/
def QueriesAtMost (S : BackdoorSimulator N m) (D : Distinguisher N m) (T : ℝ) : Prop :=
  ∀ d ∈ D.support, ∀ RO, ∀ coins ∈ S.init.support, S.queries RO d coins ≤ T

/-- `AsksOnly d p r`: however its queries are answered, `d` makes at most `p` construction queries, at most `r` backdoor
queries with one-bit answers, and no other queries. -/
inductive AsksOnly : Test N m → ℕ → ℕ → Prop
  | ret {b p r} : AsksOnly (.ret b) p r
  | construction {a k p r} : (∀ answer, AsksOnly (k answer) p r) → AsksOnly (.ask (.inl a) k) (p + 1) r
  | backdoor {i f k p r} : (∀ answer, AsksOnly (k answer) p r) → AsksOnly (.ask (.inr (.backdoor i 1 f)) k) p (r + 1)

/-! ## Single-stage games -/

/-- A game is a randomized algorithm that evaluates the hash function (on the left), sends messages to the attacker and
gets its replies (on the right), and in the end says whether the attacker has won. -/
abbrev SingleStageGame (N m : ℕ) (Message Reply : Type) := Law (QueryAlg (Fin N ⊕ Message) (Word m ⊕ Reply) Bool)

/-- An attacker replies to messages with the help of an oracle from `Q` to `R`. Like a simulator it is randomized,
computationally unbounded, and keeps a state. -/
abbrev Attacker (Message Reply Q R : Type) := Simulator Message Reply Q R

/-- What happens in one execution of a game. -/
structure Execution (Q : Type) where
  /-- Whether the attacker wins. -/
  won : Bool
  /-- How often the game evaluates the hash function. -/
  evaluations : ℕ
  /-- The attacker's queries. -/
  queries : List Q

variable {Message Reply Q R : Type}

/-- Play a game whose oracle is `hash`, against an attacker whose oracle is `O`. -/
def play (hash : Table N m) (O : Q → R) (A : Attacker Message Reply Q R) :
    QueryAlg (Fin N ⊕ Message) (Word m ⊕ Reply) Bool → A.State → Execution Q
  | .ret won, _ => ⟨won, 0, []⟩
  | .ask (.inl a) k, s =>
    let rest := play hash O A (k (.inl (hash a))) s
    { rest with evaluations := rest.evaluations + 1 }
  | .ask (.inr message) k, s =>
    let turn := A.step s message
    let rest := play hash O A (k (.inr (turn.run O).1)) (turn.run O).2
    { rest with queries := turn.asked O ++ rest.queries }

/-- The backdoored model. The game's hash function is the XOR, and the attacker has both hash functions and both
backdoors. -/
def playBackdoored (G : SingleStageGame N m Message Reply) (A : Attacker Message Reply (Query N m) (List Bit)) :
    Law (Execution (Query N m)) := do
  let H ← unif (Fin 2 → Table N m)
  return play (xorCombiner H) (oracles H) A (← G) (← A.init)

/-- The random-oracle model. The game and the attacker share one random function, which has no backdoor. -/
def playRandomOracle (G : SingleStageGame N m Message Reply) (B : Attacker Message Reply (Fin N) (Word m)) :
    Law (Execution (Fin N)) := do
  let RO ← unif (Table N m)
  return play RO RO B (← G) (← B.init)

/-- The probability that the attacker wins. -/
def winning (E : Law (Execution Q)) : ℝ := E.pr (·.won = true)

/-! ## One-wayness, pseudorandomness and collision resistance -/

/-- A randomized, computationally unbounded algorithm that has both hash functions and both backdoors. -/
abbrev Attack (N m : ℕ) (α : Type) := Law (QueryAlg (Query N m) (List Bit) α)

/-- However its queries are answered, `A` receives at most `q` bits. -/
def Attack.ReceivesAtMost {α : Type} (A : Attack N m α) (q : ℕ) : Prop := ∀ a ∈ A.support, a.CostsAtMost Query.bits q

/-- The law of the output of `A`, when the hash functions are `H`. -/
def Attack.output {α : Type} (A : Attack N m α) (H : Fin 2 → Table N m) : Law α := A.map (·.run (oracles H))

/-- The probability that `A`, given the value of the XOR at a random input, finds a preimage. -/
def inversionProbability [NeZero N] (A : Word m → Attack N m (Fin N)) : ℝ :=
  (unif (Fin 2 → Table N m)).ex fun H => (unif (Fin N)).ex fun a =>
    ((A (xorCombiner H a)).output H).pr fun b => xorCombiner H b = xorCombiner H a

/-- The advantage of `A` in telling the value of the XOR at a secret random input from a uniform string. -/
def pseudorandomnessAdvantage [NeZero N] (A : Word m → Attack N m Bool) : ℝ :=
  |((unif (Fin 2 → Table N m)).ex fun H => (unif (Fin N)).ex fun a => ((A (xorCombiner H a)).output H).pr (· = true)) -
    (unif (Fin 2 → Table N m)).ex fun H => (unif (Word m)).ex fun y => ((A y).output H).pr (· = true)|

/-- The probability that `A` finds a collision in the XOR. -/
def collisionProbability (A : Attack N m (Fin N × Fin N)) : ℝ :=
  (unif (Fin 2 → Table N m)).ex fun H => (A.output H).pr fun (a, b) => a ≠ b ∧ xorCombiner H a = xorCombiner H b

end BackdooredHashes
