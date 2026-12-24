import MALowerBound.Census.Parallel
import MALowerBound.Learning.Efficiency

/-! # The learner makes one round of queries -/

namespace MALowerBound

open Complexity

/-- **Proposition 8.4(b)**, in the usual terms. Given its parameters in unary, its coins, a table and a point, the
learner computes the bits of its answer in polynomial time with one round of nonadaptive queries to NP. -/
theorem parallelNP_learn (𝔽 : BinaryFields) :
    ParallelNP fun ((⟨π, ρ, table, p⟩) : Σ π, Coins 𝔽 π × List (𝔽 π.κ) × Point 𝔽 π) =>
      List.ofFn (𝔽.bits (learn ∅ π ρ table p)) := by
  have : PTime enc fun a : Σ π, Coins 𝔽 π × List (𝔽 π.κ) × Point 𝔽 π => a.1 := PTree.self.fst
  have census : ByCensus ∅ enc fun a : Σ π, Coins 𝔽 π × List (𝔽 π.κ) × Point 𝔽 π =>
      learn ∅ a.1 a.2.1 a.2.2.1 a.2.2.2 := by
    refine byCensus_learn (subset_PWith rfl) ?_ ?_ ?_ ?_ <;> ptime
  exact (census.apply fun _ y => List.ofFn (𝔽.bits y)).parallelNP

end MALowerBound
