import FlatWalletOracleProof
import FastBlockTerms

/-! The grinding of a round, as a function of its error. -/
namespace SampledLists.BuiltInstances
/-- ground bits: 0 at ε ≤ 2^-132, else 4 + ceil lg (ε 2^128) -/
def gb (ε : ℚ) : ℕ := if ε ≤ 1 / 2 ^ 132 then 0 else 4 + Nat.clog 2 ⌈ε * 2 ^ 128⌉₊
end SampledLists.BuiltInstances
