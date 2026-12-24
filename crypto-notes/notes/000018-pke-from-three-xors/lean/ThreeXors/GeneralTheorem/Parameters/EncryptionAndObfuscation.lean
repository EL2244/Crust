import Mathlib
import ThreeXors.Background.Translation.WeakeningBounds
import ThreeXors.GeneralTheorem.Parameters.ConclusionsFromLocalGenerator
import ThreeXors.GeneralTheorem.Parameters.ConstantsAtOneScale
import ThreeXors.GeneralTheorem.Parameters.EncryptionFromTwoScales
import ThreeXors.GeneralTheorem.Parameters.PairingTwoScales
import ThreeXors.PublicKeys.Encryption.SchemeFromFamily
import ThreeXors.PublicKeys.Obfuscation.PolynomialTimeObfuscators

/-! # Forgetting the surplus

The construction gives security 2^(4t), and circuits as well as machines. These lemmas pass to the conclusions as
Theorems 11.1 and 11.2 state them. -/

open scoped Classical

namespace Schemes
open ThreeXors CircuitObfuscation

/-- An obfuscator that is S'-secure is S-secure for every smaller positive S. -/
theorem hides_mono {l t S S' : Nat} {O : Obfuscator l t} (h : O.Hides S') (pos : 0 < S) (le : S ≤ S') : O.Hides S :=
  fun c c' e A hA => Quantum.close_mono (h c c' e A (Quantum.working_hasCircuit_mono hA le)) pos le

/-- The security 2^(4t) that the construction gives is at least the 2^t that the theorems state. -/
theorem four (t : Nat) : 2 ^ t ≤ 2 ^ (4 * t) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Drop the bounds on the circuits of a scheme, and lower its security. -/
theorem enc_of {S S' : Nat → Nat → Nat} (le : ∀ j t, 0 < t → 0 < S j t ∧ S j t ≤ S' j t) :
    StrongEncryptionExists S' → EncryptionExists S := fun ⟨E, _, p, q, r, h⟩ =>
  ⟨E, p, q, r, fun j => let ⟨N, h⟩ := h j
    ⟨N + 1, fun t ht => Bridge.cca_mono (h t (by omega)).2.2 (le j t (by omega)).1 (le j t (by omega)).2⟩⟩

end Schemes
