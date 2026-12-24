import Shared.Complexity.Definitions.Oracle
import Shared.Cryptography.Definitions.ZeroKnowledge

/-!
# Statistical Difference and SZK relative to an oracle

Only the last four statements use this file.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

/-- An oracle is a set of strings. -/
abbrev Oracle : Type := List Bool → Bool

/-! ## Circuits with oracle gates

The wires of a circuit are numbered from 0: first the inputs, and then the gates in order. -/

/-- A gate reads a list of wires. It either asks the oracle about the string that they carry, or computes their NAND. -/
structure OracleGate where
  asks : Bool
  wires : List ℕ

instance : Coded OracleGate := .comap (fun g : OracleGate => (g.asks, g.wires)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

/-- The value of the gate, given the values of the earlier wires. Any other wire counts as 0. -/
def OracleGate.value (g : OracleGate) (O : Oracle) (earlier : List Bool) : Bool :=
  let bits := g.wires.map fun i => earlier.getD i false
  if g.asks then O bits else !bits.all id

/-- Two circuits with oracle gates, numbered 0 and 1, with the same numbers of inputs and of outputs. Each is a list of gates,
and a wire for every output. -/
structure OracleCircuitPair where
  (inputs outputs : ℕ)
  gates : F2 → List OracleGate
  out : F2 → Fin outputs → ℕ

namespace OracleCircuitPair

instance : Coded OracleCircuitPair :=
  .comap (fun C : OracleCircuitPair => (C.inputs, C.gates, (⟨C.outputs, C.out⟩ : Σ m, F2 → Fin m → ℕ)))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

variable (C : OracleCircuitPair) (O : Oracle)

/-- The output of circuit number `b` on the input `x`. -/
def run (b : F2) (x : Fin C.inputs → Bool) : Fin C.outputs → Bool :=
  let values := (C.gates b).foldl (fun earlier g => earlier ++ [g.value O earlier]) (List.ofFn x)
  fun k => values.getD (C.out b k) false

/-- The statistical distance between the outputs of the two circuits on uniform inputs. -/
def distance : ℝ := statDist (law (C.run O 0)) (law (C.run O 1))

end OracleCircuitPair

/-- Statistical Difference for circuits with `O`-gates, with the thresholds `α n` and `β n` on instances of length `n`. Instances
are padded as in `statisticalDifferenceByLength`. -/
def statisticalDifferenceRelativeTo (O : Oracle) (α β : ℕ → ℝ) (gap : ∀ n, β n < α n) :
    PromiseProblem (OracleCircuitPair × ℕ) where
  yes := {x | α (codeLength x.1 + x.2) ≤ x.1.distance O}
  no := {x | x.1.distance O ≤ β (codeLength x.1 + x.2)}
  disjoint _ yes no := absurd (le_trans yes no) (not_le.2 (gap _))

/-! ## Zero knowledge with an oracle

This is the library's definition of SZK, with the oracle given to the verifier and the simulator. The prover is unbounded, so it
may use the oracle too. -/

variable {ι : Type} [Coded ι] {Y : ι → Type} [∀ x, Coded (Y x)] (O : Oracle)

/-- One machine with the oracle `O` writes `f x` in time polynomial in the length of `x`. -/
def ComputedWith (f : ∀ x, Y x) : Prop := PolyTimeWith O fun x => encode (f x)

/-- Given `x`, one machine with fair coins and the oracle `O` draws exactly from `μ x` in polynomial time. -/
def SamplableWith (μ : ∀ x, Law (Y x)) : Prop :=
  ∃ (coins : ι → ℕ) (g : ∀ x, Str (coins x) → Y x),
    ComputedWith O coins ∧ (ComputedWith O fun p : Σ x, Str (coins x) => g p.1 p.2) ∧ ∀ x, μ x = law (g x)

/-- One machine with the oracle `O` runs the verifier `V x` on every instance `x`, in polynomial time. -/
structure IsEfficientWith (V : ι → Verifier) : Prop where
  sizes : ComputedWith O fun x => ((V x).coins, (V x).rounds, (V x).questionLength, (V x).answerLength)
  ask : ComputedWith O fun p : Σ x, (V x).View => (V p.1).ask p.2
  accepts : ComputedWith O fun p : Σ x, (V x).View => (V p.1).accepts p.2

/-- `A ∈ SZK^O`: there is an interactive proof with error at most 1/3, and on yes-instances a simulator produces the verifier's
view up to a negligible statistical distance. -/
def InSZKWith (A : PromiseProblem ι) : Prop :=
  ∃ (V : ι → Verifier) (P : ∀ x, (V x).Prover) (simulator : ∀ x, Law (V x).View) (ε : ℕ → ℝ),
    IsEfficientWith O V ∧ SamplableWith O simulator ∧ Negligible ε ∧
    (∀ x ∈ A.yes, 2 / 3 ≤ (V x).acceptance (P x)) ∧
    (∀ x ∈ A.no, ∀ cheat, (V x).acceptance cheat ≤ 1 / 3) ∧
    ∀ x ∈ A.yes, statDist (simulator x) ((V x).view (P x)) ≤ ε (codeLength x)

end StatisticalDifference
