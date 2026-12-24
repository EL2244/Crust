import EkexMemory.Pass.Parameters
import EkexMemory.Definitions.Parameters

/-! # One use of the assumption -/

noncomputable section
namespace EkexMemory.Numbers

/-- An assumed triple, with a tolerant pass and a fingerprint search for `u` marked coordinates that stay within its budget. They tolerate a share
`β` of bad pairs. -/
structure Use where
  (n H P u : ℕ)
  β : ℚ
  pass : Pass
  valid : (n, H, P) ∈ triples ∧ (1000 ≤ n ∧ n ≤ 9400 ∧ 2 * H ≤ n ∧ 8 ≤ u ∧ u ≤ 256) ∧ 1e-20 ≤ β ∧ pass.fits 53 n H P u β

end EkexMemory.Numbers
