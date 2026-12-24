import AndGates.Average
import AndGates.Checks
import AndGates.Checks.Examples
import AndGates.Explicit
import AndGates.Monomial
import AndGates.NonMalleable
import AndGates.Tight
import AndGates.TwoInputs

/-!
# An explicit function that needs nearly 3n/2 AND gates

The results are in `Statements`. The main argument is in `TwoInputs`, which is the proof to read first, and `NonMalleable`
applies it to the function of Li and Zhong. Sections 3, 4 and 5 of the paper are `Monomial`, `Tight` and `Average`.

`Circuits` brings a Boolean circuit into the paper's form, `Explicit` constructs finite fields in polynomial time, and
`Checks` tests the definitions.
-/

namespace AndGates

/-- **The claim of the title at prime lengths, with nothing assumed.** -/
theorem explicit_at_primes : ExplicitAtPrimes := by
  obtain ⟨f, explicit, monomial⟩ := exists_explicit_monomial
  refine ⟨f, explicit, fun n prime large => ?_⟩
  obtain ⟨L, eq⟩ := monomial n (prime.odd_of_ne_two (by omega))
  exact ⟨⟨L, eq⟩, eq ▸ (growing_degree n prime large).trace L 1 one_ne_zero⟩

/-- The same monomial with all its outputs. -/
theorem explicit_map_at_primes : ExplicitMapAtPrimes := by
  obtain ⟨f, explicit, power⟩ := exists_explicit_power
  refine ⟨f, explicit, fun n prime large => ?_⟩
  obtain ⟨L, eq⟩ := power n (prime.odd_of_ne_two (by omega))
  exact ⟨⟨L, eq⟩, by rw [eq]; linarith [(growing_degree n prime large).map L]⟩

end AndGates
