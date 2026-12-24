import Garbling.Definitions.Attack
import Garbling.Definitions.Scheme

/-!
# No black-box key agreement from garbled circuits

The first two statements are the separations, and the last two are the attacks on which they rest.

A construction has to work for every implementation, but its polynomials may depend on the implementation's output
lengths. So it is enough, and is what we prove, that there are output lengths for which no construction exists.
-/

namespace Garbling

/-- **Theorems 1.1 and 7.3.** Key agreement, with any polynomial number of messages, has no fully black-box construction
from a one-way function and a garbling scheme, even if the circuits may compute the function, compute labels, garble,
simulate and evaluate. -/
def NoKeyAgreementFromGarbling : Prop :=
  ∃ ℓ : Lengths, ∀ L : Language ℓ, IsEmpty (Construction (withGarbling L (blind := false)))

/-- **Theorems 4.1 and 7.3.** The same holds for blind garbling, if the circuits have no gates that evaluate. -/
def NoKeyAgreementFromBlindGarbling : Prop :=
  ∃ ℓ : Lengths, ∀ L : Language ℓ, L.EvaluationFree → IsEmpty (Construction (withGarbling L (blind := true)))

/-- **Theorem 5.3.** With the rejecting oracle and any circuit format, every protocol of cost `n` with `n` messages is
broken with loss `1 / n` at cost `O(n⁷)`. -/
def AttackOnRejectingOracle : Prop := ∃ c : ℕ, ∀ F : Format, AllProtocolsBroken .rejecting F fun n => c * n ^ 7

/-- **Theorem 5.4.** With the blind oracle and circuits that do not evaluate, the same is true at cost `O(n⁸³⁵)`. -/
def AttackOnBlindOracle : Prop :=
  ∃ c : ℕ, ∀ F : Format, F.EvaluationFree → AllProtocolsBroken .blind F fun n => c * n ^ 835

end Garbling
