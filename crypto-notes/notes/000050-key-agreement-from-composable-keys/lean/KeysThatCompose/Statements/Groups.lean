import KeysThatCompose.Definitions.Groups

/-! # Pseudorandom ciphers with keys from other groups -/

namespace KeysThatCompose
open Complexity Cryptography

/-- **Two samples suffice for the even permutations** (Corollary 6.3), with `2 n - 3` messages. -/
def TwoSamplesForEvenKeys : Prop :=
  ∀ (C : ∀ n, Cipher (EvenKey n)) (μ : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Drawable μ →
    KeyAgreementIn (fun n => 2 * n - 3)
      (AsLongAs fun n S => (μ n).collision ≤ 1 / 2 ∧ PseudorandomOn (EvenKey n) (μ n) 2 S (1 / S))

/-- **Two samples suffice for nilpotent groups** (Corollary 6.3), with `2 c + 1` messages for class `c`. -/
def TwoSamplesForNilpotentKeys : Prop :=
  ∀ (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)] (c : ℕ → ℕ),
    EfficientGroups G → (Drawable fun n => unif (G n)) → PolyTime c →
    (∀ n, 0 < c n ∧ (⊤ : Subgroup (G n)).lowerCentralSeries (c n) = ⊥) →
  ∀ (C : ∀ n, Cipher (G n)) (μ : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Drawable μ →
    KeyAgreementIn (fun n => 2 * c n + 1)
      (AsLongAs fun n S => (μ n).collision ≤ 1 / 2 ∧ PseudorandomOn (G n) (μ n) 2 S (1 / S))

/-- **Five samples suffice for solvable groups** (Corollary 7.4), with `6 d + 3` messages for derived length `d`. A
plaintext is a random encryption of one public block `x`, which may be a constant or be drawn from `ν`. -/
def FiveSamples : Prop :=
  ∀ (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)] (d : ℕ → ℕ),
    EfficientGroups G → (DrawableMasks fun n => derivedSeries (G n)) → PolyTime d →
    (∀ n, derivedSeries (G n) (d n) = ⊥) →
  ∀ (C : ∀ n, Cipher (G n)) (ν : ∀ n, Law (C n).Block), Cipher.IsEfficient C → Drawable ν →
    KeyAgreementIn (fun n => 6 * d n + 3) (AsLongAs fun n S => NearlyAll (ν n) (1 / S) fun x =>
      (∃ g : G n, g • x ≠ x) ∧ PseudorandomOn (G n) (randomEncryption (G n) x) 5 S (1 / S))

end KeysThatCompose
