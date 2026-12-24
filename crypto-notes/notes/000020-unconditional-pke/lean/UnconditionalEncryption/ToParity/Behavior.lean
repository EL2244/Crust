import UnconditionalEncryption.Construction
import Shared.Probability.Fourier.Definitions
import Shared.Probability.Uniform

/-!
# An adversary seen from outside

The reduction never looks inside the adversary. It needs only the probabilities of her outputs, so one argument serves for
Boolean and for quantum circuits.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset
set_option synthInstance.maxSize 2048

/-- `weight pk m c` is the probability that the adversary chooses the messages `m` on `pk` and then answers 0 on the
ciphertext `c`, minus the probability that she chooses them and answers 1. -/
structure Behavior {ℓ : ℕ} (D : Design ℓ) : Type where
  weight : D.PublicKey → (F2 → Str ℓ) → D.Ciphertext → ℝ
  bounded : ∀ pk (c : (F2 → Str ℓ) → D.Ciphertext), |∑ m, weight pk m (c m)| ≤ 1

namespace Behavior
variable {ℓ : ℕ} {D : Design ℓ} (E : Behavior D)

/-- The correlation of her answer with the bit `β` of the IND-CPA game. This is twice her advantage. -/
def correlation : ℝ :=
  (unif (F2 × D.GenCoins × D.EncCoins)).ex fun (β, x, γ) =>
    (∑ m, E.weight (D.publicKey x) m (D.encrypt (D.publicKey x) (m β) γ)) * bitSign β

/-- The paper's `E_{β,r}`: the expected sign of her answer when Bob's messages are `z`, and her message number `β` is masked
with the pad `r`. -/
def guess (β : F2) (r : Str ℓ) (pk : D.PublicKey) (z : Fin D.k → D.protocol.BobMessage) : ℝ :=
  ∑ m, E.weight pk m (z, r + m β)

theorem abs_guess_le (β r pk z) : |E.guess β r pk z| ≤ 1 := E.bounded pk fun m => (z, r + m β)

/-- Under a uniform pad, it makes no difference which message is masked. -/
theorem ex_guess (β pk z) :
    ((unif (Str ℓ)).ex fun r => E.guess β r pk z) = ∑ m, (unif (Str ℓ)).ex fun r => E.weight pk m (z, r) :=
  (Law.ex_sum _ _ _).trans (sum_congr rfl fun m _ => ex_unif_comp (law_add_right (m β)) fun r => E.weight pk m (z, r))

end Behavior
end UnconditionalEncryption
