import PlantedClique.Companion.TensorPca
import PlantedClique.Key
import PlantedClique.LongerKeys
import PlantedClique.TensorPca
import PlantedClique.Tradeoff

/-!
# The results, put together

Either assumption gives `Tradeoff`: one polynomial-time protocol that defeats eavesdroppers of any polynomial size, if
it is allowed enough messages. `Key.lean` obtains this from Part II of the paper, and `TensorPca.lean` from Part III.
The theorems below are then choices of the number of messages. The other statements are proved along the way.

| Statement | File |
|-|-|
| `LongerKeys` | `LongerKeys` |
| `SubhypergraphsAreHard` | `Companion/Hypergraphs` |
| `TensorPcaFromPlantedClique` | `Companion/TensorPca` |
| `AssumptionIffNearThreshold`, `TwoConsequences` | `NearThreshold` |
| `SomePatternIsHard` | `Hardness/HardPattern` |
| `SomeContractionIsHard` | `TensorPca/HardNetwork` |
-/

namespace PlantedClique

/-! ## Part II -/

/-- **Theorem 1.2.** Let the number of messages grow. -/
theorem key_agreement_from_planted_clique : KeyAgreementFromPlantedClique :=
  fun assumption _ => (tradeoff_of_planted_clique assumption).keyAgreement

/-- **Section 4.4.** Keep the number of messages constant. -/
theorem any_polynomial_gap : AnyPolynomialGap :=
  fun assumption => (tradeoff_of_planted_clique assumption).polynomialGap

/-! ## Part III -/

/-- **Theorem 14.1.** Let the number grow, and run the protocol at a root of λ. -/
theorem key_agreement_from_tensor_pca : KeyAgreementFromTensorPca :=
  fun assumption _ => (tradeoff_of_tensor_pca assumption).fastKeyAgreement (by decide)

/-- **Corollary 14.2.** -/
theorem timed_key_agreement_from_planted_clique : TimedKeyAgreementFromPlantedClique :=
  fun assumption => key_agreement_from_tensor_pca (tensor_pca_from_planted_clique assumption)

/-- The second proof of **Theorem 1.2.** -/
theorem second_proof : KeyAgreementFromPlantedClique := fun assumption _ =>
  (tradeoff_of_tensor_pca (tensor_pca_from_planted_clique assumption)).keyAgreement

end PlantedClique
