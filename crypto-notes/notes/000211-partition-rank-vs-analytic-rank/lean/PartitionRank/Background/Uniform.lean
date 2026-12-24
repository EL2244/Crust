import Shared.Probability.Basic

/-! # The uniform law gives Mathlib's means and densities -/

namespace PartitionRank

open Finset
open scoped BigOperators

variable {X : Type} [Fintype X] [Nonempty X]

theorem expect_eq_ex_unif (φ : X → ℝ) : 𝔼 x, φ x = (unif X).ex φ := by
  rw [ex_unif, Fintype.expect_eq_sum_div_card]

theorem dens_eq_pr_unif (E : X → Prop) [DecidablePred E] : dens {x | E x} = (unif X).pr E := by
  rw [pr_unif, nnratCast_dens]

end PartitionRank
