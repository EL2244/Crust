import Shared.Quantum.Definitions.Queries

/-! # Oracles that differ on a set, and catching a query in that set

These are the notions in the one-way-to-hiding lemmas of Unruh, and of Ambainis, Hamburg and Unruh. -/

noncomputable section
namespace Shared.Quantum
open Matrix
open scoped Kronecker
variable {Q Out : Type}

/-- The two oracles act alike on every basis vector outside `S`. -/
def AgreeOff (O O' : Op Q) (S : Q → Prop) : Prop := ∀ q, ¬S q → ∀ r, O r q = O' r q

namespace QueryAlgorithm
variable [Fintype Q] [DecidableEq Q]

/-- The probability of an outcome in `S`, if a uniformly chosen query of `A` is measured just before it is answered. -/
def guessProb (A : QueryAlgorithm Q Out) (O : Op Q) (S : Q → Prop) : ℝ := A.queryWeight O S / A.queries

/-- The punctured run measures, before each query, whether that query lies in `S`. This is its state after `t` queries in
the branch where the answer has always been no. It is not normalized. -/
def puncturedState (A : QueryAlgorithm Q Out) (O : Op Q) (S : Q → Prop) (t : ℕ) : Ket (Q × A.Work) :=
  evolve (fun s => A.step s * O ⊗ₖ (1 : Op A.Work) * proj fun z : Q × A.Work => ¬S z.1) t *ᵥ A.start

/-- The probability of the event Find: in the punctured run, some answer is yes. The sum is over the first such query. -/
def findProb (A : QueryAlgorithm Q Out) (O : Op Q) (S : Q → Prop) : ℝ :=
  ∑ t ∈ Finset.range A.queries, outcomeProb (A.puncturedState O S t) fun z => S z.1

/-- The probability that the punctured run ends without Find and with an output in `E`. -/
def puncturedProb (A : QueryAlgorithm Q Out) (O : Op Q) (S : Q → Prop) (E : Out → Prop) : ℝ :=
  outcomeProb (A.puncturedState O S A.queries) fun z => E (A.output z)

end QueryAlgorithm

end Shared.Quantum
