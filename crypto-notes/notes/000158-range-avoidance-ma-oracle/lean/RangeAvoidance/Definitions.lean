import Mathlib
import Shared.Complexity.Definitions.Promise
import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.Definitions.Satisfiability
import Shared.Cryptography.Definitions.Queries

/-!
# Definitions

Turing machines, polynomial time, algorithms with an oracle, promise-MA and circuits are those of the shared library.
This file adds range avoidance, the two ways of using an oracle for a promise problem, what it means to relativize,
and the black-box model.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Cryptography

/-! ## Range avoidance -/

/-- The strings of `n` bits. -/
abbrev Str (n : ℕ) : Type := Fin n → F2

/-- The string `y` is as long as the values of `G`, and is none of them. -/
def Misses {N B : ℕ} (G : Str N → Str B) (y : List F2) : Prop := y.length = B ∧ ∀ x, List.ofFn (G x) ≠ y

/-- An instance of range avoidance: a number `N` and a circuit from `N` bits to `N + 1`. -/
abbrev Instance : Type := Σ N, Netlist (Fin N) (Fin (N + 1))

/-- `f` names a missing string for every instance. -/
def SolvesAvoidance (f : Instance → List F2) : Prop := ∀ G : Instance, Misses G.2.run (f G)

/-! ## Oracles for promise problems (Definition 6.3)

An oracle `O` is consistent with the problem `Q` if `Q.SolvedBy O`: it is right where the promise holds, and arbitrary
elsewhere. The characteristic function of a set `L` is Mathlib's `L.boolIndicator`. Numbers are written in unary, so an
algorithm that is given `2 ^ m` along with its input of length `m`, and takes polynomial time, takes time `2 ^ O(m)`. -/

/-- Promise problems about bit strings. -/
abbrev Problem : Type := PromiseProblem (List Bool)

/-- The promise problems that have Merlin–Arthur proofs. -/
def prMA : Set Problem := {Q | Q.InMA}

/-- `f ∈ FP ^ C`, with loose access: one deterministic polynomial-time algorithm computes `f` with every oracle that is
consistent with a problem of `C`. It may ask questions outside the promise, but their answers must not matter. -/
def InFP (C : Set Problem) {α β : Type} [Coded α] [Coded β] (f : α → β) : Prop :=
  ∃ Q ∈ C, ∃ M : OracleAlgorithm α (List Bool) Bool β, M.IsPolyTime ∧ ∀ O, Q.SolvedBy O → M.run O = f

/-- `P ^ C`, with loose access. -/
def PLoose (C : Set Problem) : Set Lang := {L | InFP C L.boolIndicator}

/-- `E ^ C`, with loose access. -/
def ELoose (C : Set Problem) : Set Lang :=
  {L | ∃ Q ∈ C, ∃ M : OracleAlgorithm (List Bool × ℕ) (List Bool) Bool Bool, M.IsPolyTime ∧
    ∀ O, Q.SolvedBy O → ∀ x, M.run O (x, 2 ^ x.length) = L.boolIndicator x}

/-- `E ^ C`, with smart access and `advice m` bits of advice at the length `m`. Given the right advice, the algorithm asks
only questions that satisfy the promise. Nothing is asked of it when the advice is wrong. -/
def ESmart (C : Set Problem) (advice : ℕ → ℕ) : Set Lang :=
  {L | ∃ Q ∈ C, ∃ M : OracleAlgorithm (List Bool × List Bool × ℕ) (List Bool) Bool Bool, M.IsPolyTime ∧
    ∀ m, ∃ u : List Bool, u.length = advice m ∧ ∀ O, Q.SolvedBy O → ∀ x : List Bool, x.length = m →
      M.run O (x, u, 2 ^ m) = L.boolIndicator x ∧
      ∀ k < M.rounds (x, u, 2 ^ m), M.query (x, u, 2 ^ m) (M.answers O (x, u, 2 ^ m) k) ∈ Q.yes ∪ Q.no}

/-- `f ∈ FP ^ NP`. -/
def InFPNP {α β : Type} [Coded α] [Coded β] (f : α → β) : Prop := ∃ L ∈ NP, PolyTimeWith L.boolIndicator f

/-- `P ^ (SAT, f)`: polynomial time with an oracle for satisfiability and an oracle for the values of `f`. -/
def PSatAnd (f : Instance → List F2) : Set Lang := {L | PolyTimeWith (Sum.map CircuitSAT.boolIndicator f) L.boolIndicator}

/-- The languages that one polynomial-time algorithm decides with an oracle for satisfiability and any solution of range
avoidance. -/
def PSatAvoid : Set Lang :=
  {L | ∃ M : OracleAlgorithm (List Bool) ((Σ n, Netlist (Fin n) Unit) ⊕ Instance) (Bool ⊕ List F2) Bool, M.IsPolyTime ∧
    ∀ f, SolvesAvoidance f → M.run (Sum.map CircuitSAT.boolIndicator f) = L.boolIndicator}

/-! ## Relative to an oracle `A` (Definitions 6.2 and 6.3(e)) -/

/-- `prMA ^ A`: as `prMA`, but Arthur may query `A`. An algorithm with an oracle from this class needs no other access to
`A`, since it can have Arthur look a string up. -/
def prMAWith (A : Lang) : Set Problem :=
  {Q | ∃ (V : Set (List Bool × List Bool × List Bool)) (c : ℕ), CookReduces V A ∧
    let accept (x w : List Bool) := coinProb (poly c (codeLength x)) fun r => (x, w, r) ∈ V
    (∀ x ∈ Q.yes, ∃ w, w.length ≤ poly c (codeLength x) ∧ 2 / 3 ≤ accept x w) ∧ ∀ x ∈ Q.no, ∀ w, accept x w ≤ 1 / 3}

/-- `f` has an `A`-oracle circuit of size at most `s`. A gate is any function of at most two arguments, and counts 1, or it
asks `A` about a string of `k > 2` bits, and counts `k`. -/
def InOracleSize (A : Lang) {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : Circuit (Fin m) Unit, (∀ x, C.eval x () = f x) ∧
    C.Over (fun g => g.arity ≤ 2 ∨ ∀ x, g.fn x = A.boolIndicator (List.ofFn x)) ∧
    ∑ j, (if (C.gate j).arity ≤ 2 then 1 else (C.gate j).arity) ≤ s

/-- A gate in the description of an oracle circuit: an operation on two wires, or a question about the string on a list of
wires. The wires are numbered, first the inputs and then the gates. -/
abbrev OracleGate : Type := (F2 → F2 → F2) × ℕ × ℕ ⊕ List ℕ

/-- The value of a gate, given those of the wires before it. Any other wire counts as zero. -/
def OracleGate.value (A : Lang) (wires : List F2) : OracleGate → F2
  | .inl (op, i, j) => op (wires.getD i 0) (wires.getD j 0)
  | .inr l => if A.boolIndicator (l.map fun i => decide (wires.getD i 0 = 1)) then 1 else 0

/-- An instance of range avoidance relative to an oracle: a number `N` of inputs, the gates, and `N + 1` output wires. -/
abbrev OracleInstance : Type := Σ N, List OracleGate × (Fin (N + 1) → ℕ)

/-- The function that the circuit computes with the oracle `A`. -/
def OracleInstance.run (G : OracleInstance) (A : Lang) (x : Str G.1) : Str (G.1 + 1) :=
  fun k => (G.2.1.foldl (fun wires g => wires ++ [g.value A wires]) (List.ofFn x)).getD (G.2.2 k) 0

/-- A verifier with oracle gates: the numbers of bits of the witness and of the coins, the gates, and the output wire. -/
abbrev OracleVerifier : Type := ℕ × ℕ × List OracleGate × ℕ

/-- With the oracle `A`, the circuit accepts the witness `τ` and the coins `r`. -/
def OracleVerifier.Accepts (A : Lang) (V : OracleVerifier) (τ : Str V.1) (r : Str V.2.1) : Prop :=
  (V.2.2.1.foldl (fun wires g => wires ++ [g.value A wires]) (List.ofFn τ ++ List.ofFn r)).getD V.2.2.2 0 = 1

/-- The paper's promise problem `𝒬 ^ A`. -/
def oracleCircuitProblem (A : Lang) : PromiseProblem OracleVerifier where
  yes := {V | ∃ τ, 2 / 3 ≤ (unif (Str V.2.1)).pr (V.Accepts A τ)}
  no := {V | ∀ τ, (unif (Str V.2.1)).pr (V.Accepts A τ) ≤ 1 / 3}
  disjoint := fun _ ⟨τ, _⟩ no => by linarith [no τ]

/-! ## The function as a black box (Definition 12.1)

Here `G : X → Y` is an arbitrary function. Computation is free, and only probes of `G` and questions are counted. -/

/-- A Merlin–Arthur question about `G`. For each witness and each outcome of his coins, Arthur has a decision tree that
probes `G`. Nothing here limits the length of a witness, which only strengthens an impossibility result. For the
algorithm, `Short` below limits it. -/
structure Question (X Y : Type) : Type where
  (witnesses coins : ℕ)
  check : Fin (witnesses + 1) → Fin (coins + 1) → QueryAlg X Y Bool

/-- A deterministic algorithm that probes `G`, asks Merlin–Arthur questions about it, and names an element of `Y`. -/
inductive BlackBoxAlgorithm (X Y : Type) : Type
  | output (y : Y)
  | probe (x : X) (next : Y → BlackBoxAlgorithm X Y)
  | ask (V : Question X Y) (next : Bool → BlackBoxAlgorithm X Y)

variable {X Y : Type}

/-- The probability that Arthur accepts the witness `τ`. -/
def Question.accept (V : Question X Y) (G : X → Y) (τ : Fin (V.witnesses + 1)) : ℝ :=
  (unif (Fin (V.coins + 1))).pr fun ω => (V.check τ ω).run G = true

def Question.Yes (V : Question X Y) (G : X → Y) : Prop := ∃ τ, 2 / 3 ≤ V.accept G τ

def Question.No (V : Question X Y) (G : X → Y) : Prop := ∀ τ, V.accept G τ ≤ 1 / 3

namespace BlackBoxAlgorithm

/-- `M.AtMost q p k`: each path has at most `p` probes and `k` questions, and in each question Arthur makes at most `q`
probes. A `q`-query algorithm is one with `M.AtMost q q q`. -/
def AtMost : BlackBoxAlgorithm X Y → ℕ → ℕ → ℕ → Prop
  | output _, _, _, _ => True
  | probe _ next, q, p, k => 0 < p ∧ ∀ y, (next y).AtMost q (p - 1) k
  | ask V next, q, p, k => 0 < k ∧ (∀ τ ω, (V.check τ ω).AtMost q) ∧ ∀ b, (next b).AtMost q p (k - 1)

/-- In every question, Merlin sends at most `s` bits and Arthur tosses at most `s` coins. -/
def Short : BlackBoxAlgorithm X Y → ℕ → Prop
  | output _, _ => True
  | probe _ next, s => ∀ y, (next y).Short s
  | ask V next, s => V.witnesses + 1 ≤ 2 ^ s ∧ V.coins + 1 ≤ 2 ^ s ∧ ∀ b, (next b).Short s

/-- Some way of answering the borderline questions leads to the output `y`. -/
def MayOutput : BlackBoxAlgorithm X Y → (X → Y) → Y → Prop
  | output y', _, y => y' = y
  | probe x next, G, y => (next (G x)).MayOutput G y
  | ask V next, G, y => ¬V.No G ∧ (next true).MayOutput G y ∨ ¬V.Yes G ∧ (next false).MayOutput G y

/-- The algorithm asks no borderline question about `G`, and its output is `y`. -/
def SmartlyOutputs : BlackBoxAlgorithm X Y → (X → Y) → Y → Prop
  | output y', _, y => y' = y
  | probe x next, G, y => (next (G x)).SmartlyOutputs G y
  | ask V next, G, y => V.Yes G ∧ (next true).SmartlyOutputs G y ∨ V.No G ∧ (next false).SmartlyOutputs G y

end BlackBoxAlgorithm

end RangeAvoidance
