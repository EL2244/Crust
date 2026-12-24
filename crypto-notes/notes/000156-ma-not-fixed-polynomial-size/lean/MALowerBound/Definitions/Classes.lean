import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.Definitions.Promise

/-!
# Classes that the shared library does not have

`NP`, `MA`, `AM`, `PSPACE`, `DSPACE`, `NTIME`, `SIZE` and `PPoly` are those of the shared library, where they are
defined from multitape Turing machines and circuits with gates of two inputs.
-/

noncomputable section

namespace MALowerBound

open Complexity

/-- The bound `n ^ k` on a number of gates, for a real exponent `k`. -/
def power (k : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ k⌋₊

/-- Merlin–Arthur time `O(T(n))`. Merlin sends a witness `w` and Arthur tosses the coins `r`. Their length is polynomial
and within the time bound, and a Turing machine gives the verdict `V x w r` in that time. -/
def MATIME (T : ℕ → ℕ) : Set Lang :=
  {L | ∃ (M : TuringMachine) (V : List Bool → List Bool → List Bool → Bool) (b c : ℕ), ∀ x,
    let l := poly b x.length
    l ≤ c * T x.length + c ∧
    (∀ w r, w.length ≤ l → r.length = l → M.Outputs (encode (x, w, r)) [V x w r] (c * T x.length + c)) ∧
    (x ∈ L → ∃ w, w.length ≤ l ∧ 2 / 3 ≤ coinProb l (V x w ·)) ∧
    (x ∉ L → ∀ w, w.length ≤ l → coinProb l (V x w ·) ≤ 1 / 3)}

open Classical in
/-- `f` is computed in polynomial time with one round of nonadaptive queries to a language in NP. -/
def ParallelNP {α β : Type} [Coded α] [Coded β] (f : α → β) : Prop :=
  ∃ O ∈ NP, ∃ (queries : α → List (List Bool)) (output : α × List Bool → β), PolyTime queries ∧ PolyTime output ∧
    ∀ a, f a = output (a, (queries a).map fun q => decide (q ∈ O))

/-- ZPP with nonadaptive queries to NP. Given the input and its coins, the algorithm never gives a wrong answer, and it
gives an answer with probability at least `1 / 2`. -/
def ZPPParallelNP : Set Lang :=
  {L | ∃ (answer : List Bool × List Bool → Option Bool) (c : ℕ), ParallelNP answer ∧ ∀ x,
    (∀ r b, r.length = poly c x.length → answer (x, r) = some b → (b = true ↔ x ∈ L)) ∧
    1 / 2 ≤ coinProb (poly c x.length) fun r => answer (x, r) ≠ none}

end MALowerBound
