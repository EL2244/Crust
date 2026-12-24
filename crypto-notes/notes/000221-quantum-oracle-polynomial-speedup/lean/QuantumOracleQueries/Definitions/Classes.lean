import Mathlib
import Shared.Quantum.Definitions.Efficient

/-!
# Promise classes, and random oracles of infinite length

In Section 8 an oracle is a set `O` of bit strings. The first three classes are names for notions of the shared library.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Shared.Quantum

/-- A promise problem: two disjoint sets of bit strings. -/
abbrev Problem : Type := PromiseProblem (List Bool)

def PromiseBPP : Set Problem := {A | A.InBPP}

def PromiseBQP : Set Problem := {A | InBQPWith Empty.elim A}

/-- `PromiseBQP` with gates `|x, b⟩ ↦ |x, b ⊕ [x ∈ O]⟩`, one for each length of `x`. -/
def PromiseBQPWith (O : Lang) : Set Problem := {A | InBQPWith (languageGate O) A}

/-- `PromiseBPP`, where the test `V` of the input and the coins runs in polynomial time with the oracle `O`. -/
def PromiseBPPWith (O : Lang) : Set Problem :=
  {A | ∃ (V : Set (List Bool × List Bool)) (c : ℕ), CookReduces V O ∧
    let accept (x : List Bool) := coinProb (poly c (codeLength x)) fun r => (x, r) ∈ V
    (∀ x ∈ A.yes, 2 / 3 ≤ accept x) ∧ ∀ x ∈ A.no, accept x ≤ 1 / 3}

/-- A **random oracle** contains each string independently with probability 1/2. So `∀ᵐ O ∂randomLanguage` reads "with
probability 1 over a random oracle `O`". -/
abbrev randomLanguage : MeasureTheory.Measure Lang := ProbabilityTheory.setBernoulli Set.univ ⟨1 / 2, by norm_num⟩

end QuantumOracleQueries
