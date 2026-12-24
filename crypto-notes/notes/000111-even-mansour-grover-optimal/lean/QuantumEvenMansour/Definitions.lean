import Shared.Quantum.Definitions.Queries

/-! # The iterated Even–Mansour cipher and its quantum attackers

Amplitudes are complex. An attacker is limited only in its number of queries, and is fixed before the key and the
permutations are drawn. -/

noncomputable section
namespace QuantumEvenMansour
open Matrix Equiv Shared.Quantum
open scoped BigOperators Kronecker

/-! ## The cipher -/

/-- A string of `n` bits. Addition is XOR. -/
abbrev Block (n : ℕ) : Type := Fin n → ZMod 2

/-- The cipher x ↦ kᵣ + Pᵣ(⋯ k₁ + P₁(k₀ + x) ⋯), where P₁ is `P 0`. A product of permutations is applied from right to
left. -/
def cipher {n : ℕ} : {r : ℕ} → (k : Fin (r + 1) → Block n) → (P : Fin r → Perm (Block n)) → Perm (Block n)
  | 0, k, _ => Equiv.addRight (k 0)
  | _ + 1, k, P => cipher (Fin.tail k) (Fin.tail P) * P 0 * Equiv.addRight (k 0)

/-! ## Attackers -/

/-- A query names one of `m` permutations, a direction and a block, and has room for the response. -/
abbrev QueryRegister (n m : ℕ) : Type := (Fin m × Bool × Block n) × Block n

/-- A shortcut for Lean's search for instances. -/
instance (n m : ℕ) : DecidableEq (QueryRegister n m) := inferInstance

/-- Superposition access to the permutations `P i` and their inverses: |i, ±, x⟩|y⟩ ↦ |i, ±, x⟩|y + Pᵢ^±(x)⟩.
A query does nothing if the response register is in uniform superposition, so the paper's idle symbol ⊥ is not needed.
The file `Idle` proves this. -/
def oracle {n m : ℕ} (P : Fin m → Perm (Block n)) : Op (QueryRegister n m) :=
  standardOracle fun x => bothWays (P x.1) x.2

/-- A quantum algorithm with two oracles. One acts on the register `Q`, as for a `QueryAlgorithm`. The other takes a
classical question in `C` and gives an answer in `R`. The algorithm decides as it goes which of them to call, and can keep
the questions and answers in its workspace. -/
structure Q1Algorithm (Q : Type) [Fintype Q] [DecidableEq Q] (C R : Type) : Type 1 where
  Work : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  /-- The number of queries of both kinds together. -/
  queries : ℕ
  start : Ket (Q × Work)
  start_isState : IsState start
  /-- This function of the registers is measured before each query. The outcome `some x` is the classical question `x`,
  and `none` asks for a superposition query. -/
  ask : Q × Work → Option C
  /-- The unitary that follows query number `t`. After a classical query it depends on the answer. -/
  step : ℕ → Option R → Op (Q × Work)
  step_isUnitary : ∀ t y, IsUnitary (step t y)

attribute [instance] Q1Algorithm.fintype Q1Algorithm.decidableEq

/-- The state after the measurements have given these outcomes, the latest first. Its squared length is their
probability. -/
def Q1Algorithm.state {Q C R : Type} [Fintype Q] [DecidableEq Q] (A : Q1Algorithm Q C R) (O : Op Q) (answer : C → R) :
    List (Option C) → Ket (Q × A.Work)
  | [] => A.start
  | none :: past =>
    A.step past.length none *ᵥ O ⊗ₖ (1 : Op A.Work) *ᵥ proj (A.ask · = none) *ᵥ A.state O answer past
  | some x :: past =>
    A.step past.length (some (answer x)) *ᵥ proj (A.ask · = some x) *ᵥ A.state O answer past

/-- An attacker ends with a general measurement, which may depend on a hint that arrives after its last query. -/
structure FinalMeasurement (ι Hint Out : Type) [Fintype ι] [DecidableEq ι] [Fintype Out] : Type where
  effect : Hint → Out → Op ι
  isPOVM : ∀ hint, IsPOVM (effect hint)

/-- Born's rule. -/
def FinalMeasurement.prob {ι Hint Out : Type} [Fintype ι] [DecidableEq ι] [Fintype Out]
    (M : FinalMeasurement ι Hint Out) (ψ : Ket ι) (hint : Hint) (out : Out) : ℝ :=
  expectation (M.effect hint out) (ketbra ψ ψ)

/-- The three kinds of access to the cipher. -/
inductive Model | Q1 | Q2 | fullCodebook

/-- An attacker on `r` rounds of `n` bits that makes at most `q` queries in all. In every model it can query the round
permutations and their inverses in superposition. The algorithm `A` makes the queries and has no output of its own; the
measurement `M` of all its registers gives the output. -/
inductive Attacker (n r q : ℕ) (Hint Out : Type) [Fintype Out] : Model → Type 1
  /-- It queries the cipher and its inverse classically. -/
  | q1 (A : Q1Algorithm (QueryRegister n r) (Bool × Block n) (Block n)) (few : A.queries ≤ q)
      (M : FinalMeasurement (QueryRegister n r × A.Work) Hint Out) : Attacker n r q Hint Out .Q1
  /-- The cipher is one more permutation in its oracle, with the number 0. -/
  | q2 (A : QueryAlgorithm (QueryRegister n (r + 1)) Unit) (few : A.queries ≤ q)
      (M : FinalMeasurement (QueryRegister n (r + 1) × A.Work) Hint Out) : Attacker n r q Hint Out .Q2
  /-- It is given the whole table `E` of the cipher for free. -/
  | fullCodebook (A : (E : Perm (Block n)) → QueryAlgorithm (QueryRegister n r) Unit) (few : ∀ E, (A E).queries ≤ q)
      (M : ∀ E, FinalMeasurement (QueryRegister n r × (A E).Work) Hint Out) : Attacker n r q Hint Out .fullCodebook

variable {n r q : ℕ} {model : Model}

/-- The probability of the output `out`, when the round permutations are `P` and the attacker's cipher is `E`. -/
def Attacker.prob {Hint Out : Type} [Fintype Out] (attacker : Attacker n r q Hint Out model)
    (P : Fin r → Perm (Block n)) (E : Perm (Block n)) (hint : Hint) (out : Out) : ℝ :=
  match attacker with
  | .q1 A _ M =>
    ∑ outcomes : Fin A.queries → Option (Bool × Block n),
      M.prob (A.state (oracle P) (bothWays E) (List.ofFn outcomes)) hint out
  | .q2 A _ M => M.prob (A.state (oracle (Fin.cons E P)) A.queries) hint out
  | .fullCodebook A _ M => (M E).prob ((A E).state (oracle P) (A E).queries) hint out

/-! ## Security

The key `K` is uniform in `Key`, and `k K i` is its round key number `i`. Mathlib's `𝔼` is the mean over a nonempty
finite type. -/

variable {Key : Type} [Fintype Key]

/-- `f K` is uniformly distributed. For a tuple of round keys, this says that they are independent and uniform. -/
def IsUniform [Nonempty Key] {α : Type} [Fintype α] [Nonempty α] (f : Key → α) : Prop :=
  (PMF.uniformOfFintype Key).map f = PMF.uniformOfFintype α

/-- The probability of accepting the true cipher. The attacker is told the key after its last query. -/
def realAcceptance (k : Key → Fin (r + 1) → Block n) (A : Attacker n r q Key Bool model) : ℝ :=
  𝔼 K : Key, 𝔼 P : Fin r → Perm (Block n), A.prob P (cipher (k K) P) K true

/-- The probability of accepting a uniform permutation that is independent of the key and of the rounds. -/
def idealAcceptance (A : Attacker n r q Key Bool model) : ℝ :=
  𝔼 K : Key, 𝔼 P : Fin r → Perm (Block n), 𝔼 E : Perm (Block n), A.prob P E K true

/-- The probability that an attacker who gets no hint outputs the key. -/
def keyRecovery (k : Key → Fin (r + 1) → Block n) (A : Attacker n r q Unit Key model) : ℝ :=
  𝔼 K : Key, 𝔼 P : Fin r → Perm (Block n), A.prob P (cipher (k K) P) () K

/-- Adv(q) ≤ ε. The attacker may ignore its hint, so this also bounds the strong pseudorandom permutation advantage. -/
def AdvantageAtMost (model : Model) (k : Key → Fin (r + 1) → Block n) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Attacker n r q Key Bool model, |realAcceptance k A - idealAcceptance A| ≤ ε

/-- Succ(q) ≤ ε. -/
def KeyRecoveryAtMost (model : Model) (k : Key → Fin (r + 1) → Block n) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Attacker n r q Unit Key model, keyRecovery k A ≤ ε

/-- The number of rounds that a theorem asks for in each of the three models. -/
def Model.rounds (q1 q2 codebook : ℕ) : Model → ℕ
  | .Q1 => q1
  | .Q2 => q2
  | .fullCodebook => codebook

end QuantumEvenMansour
