import ApproximateObfuscation.Batches
import ApproximateObfuscation.Limits
import ApproximateObfuscation.Obfuscators
import ApproximateObfuscation.Sanity
import ApproximateObfuscation.SingleQuery

/-!
# One-way functions rule out approximate obfuscation

The family that answers a single query (`singleQueryFamily`) tolerates a few errors. Batches turn this into any agreement
above one half, and such a family defeats every obfuscator.
-/

namespace ApproximateObfuscation

/-- **Theorem 1.1.** -/
theorem robustlyUnobfuscatableFunctions : RobustlyUnobfuscatableFunctions := singleQueryFamily.robust

/-- **Corollary 7.2.** -/
theorem noApproximateObfuscator : NoApproximateObfuscator := robustlyUnobfuscatableFunctions.noApproximateObfuscator

/-- **Corollary 7.3.** -/
theorem noRandomOracleObfuscator : NoRandomOracleObfuscator := robustlyUnobfuscatableFunctions.noRandomOracleObfuscator

/-- **Corollary 7.4.** -/
theorem noOneBitObfuscator : NoOneBitObfuscator := robustlyUnobfuscatableFunctions.noOneBitObfuscator

/-- So one-way functions are exactly what it takes to have such a family, for agreement `2 / 3`. -/
theorem oneWayFunctionsExist_iff (𝒜 : Attackers) :
    OneWayFunctionsExist 𝒜 ↔ ∃ F : Family, F.IsEfficient ∧ F.Hides 𝒜 ∧ F.Extractable fun _ => 1 / 3 := by
  refine ⟨fun oneWay => ?_, fun ⟨F, efficient, hides, extractable⟩ => oneWayFunctionsAreNecessary 𝒜 F efficient hides extractable⟩
  rw [show (1 / 3 : ℝ) = 1 / 2 - 1 / (6 : ℕ) by norm_num]
  exact robustlyUnobfuscatableFunctions 𝒜 oneWay (fun _ => 6) (fun _ => by norm_num) ⟨6, fun _ => Nat.le_add_left ..⟩

/-- A last check that the definitions fit together: the assumption is a real one. -/
theorem OneWayFunctionsExist.P_ne_NP (h : OneWayFunctionsExist .uniform) : Complexity.P ≠ Complexity.NP := fun collapse =>
  let ⟨O, obfuscates, _⟩ := obfuscatorsIfPEqualsNP collapse (1 / 4) (by norm_num)
  noApproximateObfuscator _ h (1 / 4) (by norm_num) ⟨O, obfuscates⟩

end ApproximateObfuscation
