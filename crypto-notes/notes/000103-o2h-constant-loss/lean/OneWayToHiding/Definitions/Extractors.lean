import OneWayToHiding.Definitions.Circuits
import Shared.Probability.Definitions

/-! # Attackers and extractors (Section 9 of the paper) -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
variable {a b : ℕ} {Q : Type}

/-! ## The attacker -/

/-- An attacker is a circuit with an output qubit. Her input, her coins and her advice are in her initial state. -/
structure Attacker (a b : ℕ) : Type 1 where
  Qubit : Type
  [fintype : Fintype Qubit]
  [decidableEq : DecidableEq Qubit]
  circuit : Circuit a b Qubit
  output : Qubit

attribute [instance] Attacker.fintype Attacker.decidableEq

/-- The probability that she accepts, from the initial state `ψ`. -/
def Attacker.accepts (A : Attacker a b) (ψ : Ket (A.Qubit → Bool)) (O side : Oracle a b) : ℝ :=
  outcomeProb (A.circuit.op O side *ᵥ ψ) fun z => z A.output = true

/-- What an extractor is given: one copy of her initial state, the oracles, and a test for membership in `S`. -/
structure Environment (A : Attacker a b) where
  start : Ket (A.Qubit → Bool)
  start_isState : IsState start
  (O side : Oracle a b)
  S : Set (Bits a)

/-- She is to tell `O₀` from `O₁`. Both agree with the extractor's oracle outside `S`.

The theorems are about a law `μ` on settings, so all of these are random variables with any joint distribution. -/
structure Setting (A : Attacker a b) extends Environment A where
  (O₀ O₁ : Oracle a b)
  agree : ∀ x, x ∉ S → O₀ x = O x ∧ O₁ x = O x

variable {A : Attacker a b}

/-- Her advantage Δ. -/
def advantage (μ : Law (Setting A)) : ℝ :=
  μ.ex fun s => |A.accepts s.start s.O₀ s.side - A.accepts s.start s.O₁ s.side|

/-- Given her initial state and the extractor's oracles, each input lies in `S` with probability at most `p`. -/
def Unpredictable (μ : Law (Setting A)) (p : ℝ) : Prop :=
  ∀ x view, (μ.pr fun s => x ∈ s.S ∧ (s.start, s.O, s.side) = view) ≤ p * μ.pr fun s => (s.start, s.O, s.side) = view

/-! ## The extractor -/

/-- An extractor can do what an attacker can, and also test and measure. -/
inductive Instruction (a b : ℕ) (Q : Type)
  | apply (o : Operation a b Q)
  /-- A membership query: flip one qubit if a register holds an element of `S`. -/
  | test (w : Fin a ⊕ Unit ↪ Q)
  /-- Measure a qubit. If it is 1, stop, and output the measured value of a register. -/
  | outputIf (q : Q) (register : Fin a → Q)
  /-- Measure a qubit. If it is 1, stop without an output. -/
  | giveUpIf (q : Q)

abbrev Program (a b : ℕ) (Q : Type) : Type := List (Instruction a b Q)

open Classical in
/-- The probability that a program outputs an element of `goal`. A program that reaches its end has no output.
After a measurement the state is not normalized: its squared length is the probability of getting that far. -/
def Program.outputs [Fintype Q] [DecidableEq Q] (O side : Oracle a b) (S goal : Set (Bits a)) :
    Program a b Q → Ket (Q → Bool) → ℝ
  | [], _ => 0
  | .apply o :: P, ψ => outputs O side S goal P (o.op O side *ᵥ ψ)
  | .test w :: P, ψ => outputs O side S goal P (onWires w (xorOracle fun x _ => decide (x ∈ S)) *ᵥ ψ)
  | .outputIf q register :: P, ψ =>
    outcomeProb ψ (fun z => z q = true ∧ z ∘ register ∈ goal) + outputs O side S goal P (proj (· q = false) *ᵥ ψ)
  | .giveUpIf q :: P, ψ => outputs O side S goal P (proj (· q = false) *ᵥ ψ)

def Instruction.cost (p : Prices) : Instruction a b Q → ℕ
  | .apply o => o.cost p
  | .test _ => p.test
  | .outputIf _ _ | .giveUpIf _ => 1

def Program.cost (p : Prices) (P : Program a b Q) : ℕ := (P.map (Instruction.cost p)).sum

def Program.memory (P : Program a b Q) : ℕ := Circuit.memory (P.filterMap fun | .apply o => some o | _ => none)

/-- An extractor draws a program at random, and runs it on her qubits and on ancillas that start at 0. -/
structure Extractor (A : Attacker a b) : Type 1 where
  Ancilla : Type
  [fintype : Fintype Ancilla]
  [decidableEq : DecidableEq Ancilla]
  program : Law (Program a b (A.Qubit ⊕ Ancilla))

attribute [instance] Extractor.fintype Extractor.decidableEq

namespace Extractor
variable (E : Extractor A)

/-- The probability that it outputs an element of `goal`. -/
def outputs (e : Environment A) (goal : Set (Bits a)) : ℝ :=
  E.program.ex fun P => P.outputs e.O e.side e.S goal fun z => e.start (z ∘ Sum.inl) * zeros (z ∘ Sum.inr)

/-- The probability that it **finds** an element of `S`. -/
def finds (μ : Law (Setting A)) : ℝ := μ.ex fun s => E.outputs s.toEnvironment s.S

/-- The same for an extractor that has **both oracles**. Ours need less: a coin picks one of the two for the whole run, and the
program is not told which. -/
def findsWithBoth (μ : Law (Setting A)) : ℝ :=
  μ.ex fun s => (E.outputs { s.toEnvironment with O := s.O₀ } s.S + E.outputs { s.toEnvironment with O := s.O₁ } s.S) / 2

/-- The probability that it **detects** a crucial query, which it reports by giving any output at all. -/
def detects (μ : Law (Setting A)) : ℝ := μ.ex fun s => E.outputs s.toEnvironment Set.univ

/-- Detecting would be easy without a limit on **false alarms**. If `S` is unpredictable, then the extractor reports with
probability at most `F` times that of guessing an element. In particular it never reports if `S` is empty. -/
def FalseAlarms (F : ℝ) : Prop := ∀ μ p, Unpredictable μ p → E.detects μ ≤ F * p

/-- Whichever program it draws has at most this cost and this memory. -/
def Uses (p : Prices) (cost : ℝ) (memory : ℕ) : Prop := ∀ P ∈ E.program.support, P.cost p ≤ cost ∧ P.memory ≤ memory

def NeverTests : Prop := ∀ P ∈ E.program.support, ∀ w, .test w ∉ P

open Classical in
/-- It **only watches** her. Apart from working on its ancillas and looking at the input registers of her queries, it does nothing
but run her circuit once, forwards. (The filter on the right drops only her gates on no qubits, which are global phases.) -/
def OnlyWatches : Prop :=
  let isInput (r : Fin a → A.Qubit ⊕ E.Ancilla) : Prop := ∃ v, .query v ∈ A.circuit ∧ ∀ i, r i = .inl (v (.inl i))
  let watching : Instruction a b (A.Qubit ⊕ E.Ancilla) → Prop
    | .apply (.gate g) => ∀ i, (g.wires i).isRight
    | .apply _ => False
    | .test w => (w (.inr ())).isRight ∧ isInput fun i => w (.inl i)
    | .outputIf q register => q.isRight ∧ isInput register
    | .giveUpIf q => q.isRight
  ∀ P ∈ E.program.support,
    P.filter (¬watching ·) = (A.circuit.map fun o => .apply (o.map Function.Embedding.inl)).filter (¬watching ·)

end Extractor

/-! ## Units of cost -/

/-- The cost of **one run**: her own cost, with some tests and five gates added for each query, and two gates at the end. -/
def Attacker.run (A : Attacker a b) (p : Prices) (tests : ℕ) : ℕ :=
  A.circuit.cost p + A.circuit.queries * (tests * p.test + 5) + 2

/-- The cost of **three runs**, if each of d^(1/3) segments is rounded up by one operation. -/
def Attacker.threeRuns (A : Attacker a b) (p : Prices) (d : ℕ) : ℝ :=
  3 * (A.run p 1 + d ^ (1 / 3 : ℝ) * (p.query + p.side + p.test + 6))

/-- She **fits** into `n` blocks of `h` gates (Section 11.1). A circuit over any `k` kinds of gate with at most one array does,
with `n` about its cost divided by `h` (`Attacker.fits_of_gates`). -/
structure Attacker.Fits (A : Attacker a b) (k h n : ℕ) : Prop where
  /-- She uses the gates of the paper, which for u = √2 - 1 include the universal pair of Toffoli and Hadamard. She may also use
  `k` other kinds of gate, each as often as she likes. The paper has k = 0. -/
  gates : ∃ (u : ℝ) (others : List QGate), others.length ≤ k ∧
    ∀ g, .gate g ∈ A.circuit → g.gate ∈ reflectionGates u ∨ g.gate ∈ others
  /-- She has at most one array, with fixed registers for the address and the data. -/
  oneArray : ∀ m m', .access m ∈ A.circuit → .access m' ∈ A.circuit → m = m'
  /-- A query is counted as `h` gates, which is at least two for each of its qubits. -/
  width : 2 * (a + b) ≤ h
  cost : A.circuit.cost ⟨h, h, h⟩ < n * h

/-- The gates in one step of the walk, if n ≤ 2^l. For k = 0 this is the count of Proposition 11.1, in which each of her gates
becomes 13. Every further kind of gate adds 24 to that factor. -/
def stepGates (k h l : ℕ) : ℕ := (13 + 24 * k) * h + 12 * l + 47

/-- The resources of **`t` steps of the walk**. Besides its gates, a step has one query, one side query and two tests. The bound
holds for all prices, so it limits each of these by itself. The gates of one more step pay for the beginning and the end.
All steps share their arrays. -/
def Extractor.WithinSteps (E : Extractor A) (k h n l t : ℕ) : Prop :=
  ∀ p, E.Uses p ((t + 1) * stepGates k h l + t * (p.query + p.side + 2 * p.test))
    (4 * n * stepGates k h l + 4 * A.circuit.memory)

end OneWayToHiding
