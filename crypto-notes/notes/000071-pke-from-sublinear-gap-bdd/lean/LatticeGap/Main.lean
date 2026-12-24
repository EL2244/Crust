import LatticeGap.Existence
import LatticeGap.Problems.Corollary
import LatticeGap.Sampling.Primes
import LatticeGap.Scheme.Small
import LatticeGap.Simulation.UniformRatio
import LatticeGap.Smoothing.Theorem
/-! # All the results of the paper -/
namespace LatticeGap

/-- The title (`Existence`). -/
example : EncryptionFromDecoding := encryption_from_decoding

/-- Theorem 1.1 (`Sampling.Primes`, the folder `Scheme`, and `Security`). -/
example : RandomPrimes ∧ SchemeIsEfficient ∧ SchemeIsSmall ∧ SchemeIsCorrect ∧ DistinguisherDecodes :=
  ⟨random_primes, scheme_is_efficient, scheme_is_small, scheme_is_correct, distinguisher_decodes⟩

/-- Corollary 11.5 (`Security` and `Problems.Corollary`). -/
example : SecureUnlessEasy ∧ OtherProblems := ⟨secure_unless_easy, other_problems⟩

/-- Theorem 10.1 and the uniform ratio (`Smoothing.Theorem` and `Simulation.UniformRatio`). -/
example : Smoothing ∧ RatioIsUniform := ⟨smoothing, ratio_is_uniform⟩

end LatticeGap
