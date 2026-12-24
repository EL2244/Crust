import BlackBoxHypothesis.Family
import ApproximateObfuscation.SingleQuery

/-!
# The family of the companion paper (note 000130)

Propositions 4.1 and 4.2 are proved in "One-Way Functions Rule Out Approximate Obfuscation". This is the only place where a theorem of
that paper is used.
-/

namespace BlackBoxHypothesis

open Complexity Cryptography

/-- One-way functions give a family whose key can be extracted from circuits with errors, while its first `n` bits are hidden from
queries. -/
theorem exists_family (𝒜 : ApproximateObfuscation.Attackers) (oneWay : ApproximateObfuscation.OneWayFunctionsExist 𝒜) :
    ∃ F : ExtractableFamily, F.Hides 𝒜 := by
  obtain ⟨f, c, pos, efficient, measures, hides, Ext, ⟨coins, extract, coins_efficient, extract_efficient, runs⟩, extracts⟩ :=
    ApproximateObfuscation.singleQueryFamily 𝒜 oneWay
  refine ⟨{
    toCheckedFamily := f, efficient, measures, coins, coins_efficient, extract, extract_efficient
    q n := c * (n + 1)
    q_pos n := by positivity
    q_efficient := by polytime
    extracts n k C low := ?_ }, hides⟩
  exact (extracts n k C (by simpa using low)).trans_eq (congrArg (·.pr (· = k)) (runs ⟨n, C⟩))

end BlackBoxHypothesis
