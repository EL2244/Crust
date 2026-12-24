import NashFromLpn.Assumptions.BitsOfSecurity
import Shared.Cryptography.Definitions.Encryption
import ThreeXors.Definitions.AnyPredicate
import ThreeXors.Statements.GeneralTheorem

/-!
# What the companion papers assume and what they supply (Section 10.1)

Lemma 10.4 leads from each assumption to the hypothesis of the construction of Three XORs, and Theorem 10.5 leads from there to
encryption and obfuscators. Here are the two ends of that route, in the working definitions of the Lean proof of Three XORs.

They keep the forms of the companion papers, which say a little more than we need. Hardness is assumed only at powers of two, and
any noisy predicate that is not constant will do.
-/

namespace NashFromLpn
open ThreeXors NoisyPredicate

/-! ## The assumptions -/

/-- For some `q`, LPN is hard in the dimensions `2 ^ (q ζ)` at the noise rate `1 / 2 ^ ζ`, with any polynomial number of
samples. -/
def Hardness.LowNoiseLpn (hardness : Hardness) : Prop :=
  ∃ q > 0, ∀ C, hardness.Holds fun ζ => StandardLpn.Hard (2 ^ (q * ζ)) (2 ^ (C * ζ)) 1 (2 ^ ζ)

/-- The secret has `n = 2 ^ u` bits. From about `n ^ (1 + 1 / d)` values of the randomized predicate `P`, circuits of size `2 ^ j`
find it with probability at most 1/2. Its complement counts too, if `P` cannot tell the two apart. -/
def HidesSecret {k b : ℕ} (P : Bits (Fin k) → Fin b → Fin 2) (d u j : ℕ) : Prop := ∀ C, HasCircuit C (2 ^ j) →
  prob (draws k b u (2 ^ (u + u / d))) (fun (A, x, coins) => Same P (C (shown A (outputs P A x coins))) x) ≤ 1 / 2

/-- Some predicate that is not constant hides the secret at a noise rate `a / b < 1 / 2`, which may be 0. -/
def Hardness.SomePredicateHides (hardness : Hardness) : Prop := ∃ (k d a b : ℕ) (P : Bits (Fin k) → Fin 2),
  0 < d ∧ 2 * a < b ∧ (∃ z z', P z ≠ P z') ∧ hardness.Holds (HidesSecret (noisy P a b) d)

/-! ## The conclusions -/

/-- The obfuscators of Theorem 10.5(b). For all large `m` and all `l, s ≤ 2 ^ m` there are obfuscators for `(l, s)`, with a common
random string, that run in time `2 ^ O(m)`. For all strings but a fraction `2 ^ (-2 ^ m)` they are perfectly correct, and
`(2 ^ β, 2 ^ (l - β))`-secure for as many bits `β` as the hardness provides at the length `2 ^ m`. -/
def Hardness.Obfuscators (hardness : Hardness) : Prop :=
  ∃ m₀ h Secure, Generic.Obfuscates (m₀ < ·) ([·]) h id id Secure ∧ hardness.Holds Secure

/-- There are a public-key encryption scheme and such obfuscators. -/
structure Hardness.Schemes (hardness : Hardness) : Prop where
  encryption : Cryptography.CCAEncryptionExists hardness.level
  obfuscators : hardness.Obfuscators

end NashFromLpn
