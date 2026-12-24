import ShallowCiphers.Imported.SumsOfProducts
import ShallowCiphers.LowRank.Counting

/-! # Part 1: low depth is a kind of structure

The table of a shallow function has rank at most 2^(μ^α) with α < 1, whatever its gates are. This is the theorem of our
paper on sums of products (note 000161) (`Imported.SumsOfProducts`). The table of a random function has a higher rank
(`LowRank.Counting`). So if shallow tables can look random, their low rank is hidden. -/

namespace ShallowCiphers
open Filter

theorem few_groups_suffice : Statements.FewGroupsSuffice := fun d =>
  let ⟨p, α, below_one, low⟩ := shallow_functions_are_sums d
  ⟨p, α, below_one, low.mono fun _ low f shallow _ many => (low f shallow).more_groups many⟩

/-- **Theorem 2.2.** -/
theorem shallow_functions_have_low_rank : Statements.ShallowFunctionsHaveLowRank := fun d => by
  obtain ⟨p, α, below_one, low⟩ := few_groups_suffice d
  refine ⟨α, below_one, ?_⟩
  have many : ∀ᶠ μ : ℕ in atTop, μ.log2 ^ p ≤ groups μ := by growth
  filter_upwards [low, many] with μ low many f shallow
  exact low f shallow (groups μ) many

/-- **Hidden low rank.** The tables that look random are those of the pseudorandom formulas. -/
theorem hidden_low_rank : Statements.HiddenLowRank := fun formulas c => by
  obtain ⟨d, random⟩ := formulas c
  obtain ⟨p, α, below_one, low⟩ := shallow_functions_are_sums d
  refine ⟨p, α, below_one, ?_⟩
  filter_upwards [random, low] with μ random low
  exact random.mono low le_rfl le_rfl

end ShallowCiphers
