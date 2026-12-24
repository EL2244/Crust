import Vrf.Combiner.Proof.Unique
import Vrf.Combiner.Proof.Secret
/-! # The theorems on designs/d-hybrid -/
namespace Vrf.Combiner.Main
theorem unique : HybridUnique ∧ PairUnique ∧ EcvrfUnique := ⟨hybridUnique, pairUnique, ecvrfUnique⟩
theorem unbiased : HybridUnbiased ∧ PairUnbiased := ⟨hybridUnbiased, pairUnbiased⟩
theorem pseudorandom : EitherUnpredictable ∧ EitherPseudorandom ∧ EitherSimulated :=
  ⟨eitherUnpredictable, eitherPseudorandom, eitherSimulated⟩
theorem correct : EcvrfCorrect ∧ PairCorrect := ⟨ecvrfCorrect, pairCorrect⟩
end Vrf.Combiner.Main
