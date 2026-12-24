import Shared.Quantum.Definitions.Queries
import Shared.Probability.Definitions

/-! # What can be done with a given number of queries

The oracle is `O k`, for an unknown `k`. One algorithm has to work for every `k`.

These notions are exact, and are meant for upper bounds with every `O k` unitary. Their negations are not lower bounds in the
usual sense, which allow errors. -/

noncomputable section
namespace Shared.Quantum
variable {K Q In Out : Type} [Fintype Q] [DecidableEq Q]

/-- One algorithm with at most `q` queries has the output distribution `p k` when its oracle is `O k`. -/
def HasQueryAlgorithm (O : K → Op Q) (p : K → Law Out) (q : ℕ) : Prop :=
  ∃ A : QueryAlgorithm Q Out, A.queries ≤ q ∧ ∀ k E, A.prob (O k) E = (p k).pr E

/-- One algorithm with at most `q` queries applies the channel `Φ k` when its oracle is `O k`. They agree on all matrices, so
`Φ k` has to be linear: the channel that prepares `σ` is `fun ρ => ρ.trace • σ`. -/
def HasQueryChannel [Fintype In] [DecidableEq In] [Fintype Out] (O : K → Op Q) (Φ : K → Op In → Op Out) (q : ℕ) : Prop :=
  ∃ A : QueryChannel Q In Out, A.queries ≤ q ∧ ∀ k ρ, A.run (O k) ρ = Φ k ρ

end Shared.Quantum
