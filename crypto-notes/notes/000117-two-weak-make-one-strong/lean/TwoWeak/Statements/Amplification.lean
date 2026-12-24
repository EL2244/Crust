import TwoWeak.Definitions.Families

/-!
# Part II: from a large advantage to a small one

The results of Section 6, and Proposition 8.10. The hypothesis and the conclusion of each have the same access model and the same
setting, uniform or non-uniform. `IsPseudorandom` includes that the new family is efficient. In the upper bounds, `ε` need not be
computable. In this part, a cascade is a plain product `π₁ ⋯ πₘ`, with no inverse.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Equiv

/-- Access to unitaries on `n` qubits, through the oracles in `S`. -/
abbrev unitaries (S : Set UnitaryOracle) (n : ℕ → ℕ) := fun κ => unitaryAccess S (n κ)

/-- Access to functions from `n` bits to `ℓ` bits. -/
abbrev functions (n ℓ : ℕ → ℕ) := fun κ => functionAccess (n κ) (ℓ κ)

/-- Forward-only or two-sided access to permutations of `n` bits. -/
abbrev ciphers (sides : Sides) (n : ℕ → ℕ) := fun κ => permutationAccess sides (n κ)

/-! ## Advantages multiply -/

/-- **Theorem 6.1.** A product of `m` independently keyed `ε`-pseudorandom unitaries is `εᵐ`-pseudorandom. -/
def ProductOfUnitaries : Prop :=
  ∀ setting S (n m : ℕ → ℕ) (ε : ℕ → ℝ) (U : Family fun κ => Unitary (n κ)), Parameters n m ε →
    U.IsPseudorandom (unitaries S n) setting ε →
    (U.product m).IsPseudorandom (unitaries S n) setting fun κ => ε κ ^ m κ

/-- **Its consequence.** `(1 - 1/poly)`-pseudorandom unitaries can be strengthened to full ones. -/
def WeakUnitariesSuffice : Prop :=
  ∀ setting S (n : ℕ → ℕ) (c : ℕ) (U : Family fun κ => Unitary (n κ)), IsBlockLength n →
    U.IsPseudorandom (unitaries S n) setting (fun κ => 1 - 1 / (κ ^ c + c)) →
    ∃ m, PolyTime m ∧ (U.product m).IsPseudorandom (unitaries S n) setting 0

/-- **Theorem 6.2(a).** The XOR of `m` `ε`-pseudorandom functions, with a whitening key, is `εᵐ`-pseudorandom. -/
def WhitenedXor : Prop :=
  ∀ setting (n ℓ m : ℕ → ℕ) (ε : ℕ → ℝ) (f : Family fun κ => Block (n κ) → Block (ℓ κ)), Parameters n m ε → PolyTime ℓ →
    f.IsPseudorandom (functions n ℓ) setting ε →
    (f.xor m).whitenInput.IsPseudorandom (functions n ℓ) setting fun κ => ε κ ^ m κ

/-- **Theorem 6.2(b).** A cascade of `m` `ε`-pseudorandom ciphers, with a whitening key at each end, is `εᵐ`-pseudorandom. -/
def WhitenedCascade : Prop :=
  ∀ setting sides (n m : ℕ → ℕ) (ε : ℕ → ℝ) (π : Family fun κ => Perm (Block (n κ))), Parameters n m ε →
    π.IsPseudorandom (ciphers sides n) setting ε →
    (π.product m).whitenEnds.IsPseudorandom (ciphers sides n) setting fun κ => ε κ ^ m κ

/-- **Theorem 6.3.** Without whitening keys, the cascade is `(m - (m - 1) ε) εᵐ`-pseudorandom against non-uniform distinguishers.
The paper also assumes `ε ≤ 1 - 1/poly`, which is not needed. -/
def PlainCascade : Prop :=
  ∀ sides (n m : ℕ → ℕ) (ε : ℕ → ℝ) (π : Family fun κ => Perm (Block (n κ))), Parameters n m ε →
    π.IsPseudorandom (ciphers sides n) .nonUniform ε →
    (π.product m).IsPseudorandom (ciphers sides n) .nonUniform fun κ => cascadeBound (m κ) (ε κ)

/-- The distinguisher accepts almost all elements with about the same probability. -/
def IsConcentrated {Name : Type} {G : ℕ → Type} (A : ∀ κ, Access Name (G κ)) (p : ∀ κ, G κ → ℝ) : Prop :=
  Negligible fun κ => (A κ).deviation (p κ)

/-- **Proposition 8.10.** In each of the three groups, advantages multiply against a concentrated distinguisher. -/
def AdvantagesMultiply : Prop :=
  ∀ setting (n m : ℕ → ℕ) (ε : ℕ → ℝ), Parameters n m ε →
    (∀ (ℓ : ℕ → ℕ) (f : Family fun κ => Block (n κ) → Block (ℓ κ)) p, PolyTime ℓ → f.IsPseudorandom (functions n ℓ) setting ε →
      IsEfficientTest (functions n ℓ) setting p → IsConcentrated (functions n ℓ) p →
      (f.xor m).advantage (functions n ℓ) p ≲ fun κ => ε κ ^ m κ) ∧
    (∀ sides (π : Family fun κ => Perm (Block (n κ))) p, π.IsPseudorandom (ciphers sides n) setting ε →
      IsEfficientTest (ciphers sides n) setting p → IsConcentrated (ciphers sides n) p →
      (π.product m).advantage (ciphers sides n) p ≲ fun κ => ε κ ^ m κ) ∧
    (∀ S (U : Family fun κ => Unitary (n κ)) p, U.IsPseudorandom (unitaries S n) setting ε →
      IsEfficientTest (unitaries S n) setting p → IsConcentrated (unitaries S n) p →
      (U.product m).advantage (unitaries S n) p ≲ fun κ => ε κ ^ m κ)

/-! ## The bounds are tight

Section 6.4. If pseudorandom families exist at all, then some `ε`-pseudorandom family attains each bound. For functions and
ciphers it does so against classical queries. For classical distinguishers, the same upper bounds are due to Maurer and Tessaro,
and to Tessaro in the case without whitening keys. -/

/-- A multiple of `1 / 2 ^ n` that is within `1 / 2 ^ n` of `ε` can be computed in polynomial time. -/
def HasComputableDigits (n : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∃ digits : ℕ → Binary ℕ, PolyTime digits ∧ ∀ κ, |ε κ * 2 ^ n κ - (digits κ).val| ≤ 1

/-- The bound of Theorem 6.1 is attained, with access to any one of the eight oracles or more. -/
def ProductOfUnitariesIsTight : Prop :=
  ∀ setting S n m ε, Parameters n m ε → HasComputableDigits n ε → S.Nonempty →
    (∃ U : Family _, U.IsPseudorandom (unitaries S n) setting 0) →
    ∃ U : Family _, U.IsPseudorandom (unitaries S n) setting ε ∧
      ∃ p, (U.product m).IsDistinguishedBy (unitaries S n) setting p fun κ => ε κ ^ m κ

/-- The bound of Theorem 6.2(a) is attained by classical queries. -/
def WhitenedXorIsTight : Prop :=
  ∀ setting n ℓ m ε, Parameters n m ε → HasComputableDigits n ε → PolyTime ℓ → (∀ κ, 1 ≤ ℓ κ) →
    (∃ f : Family _, f.IsPseudorandom (functions n ℓ) setting 0) →
    ∃ f : Family _, f.IsPseudorandom (functions n ℓ) setting ε ∧ ∃ p, IsClassicalTest n ℓ p ∧
      (f.xor m).whitenInput.IsDistinguishedBy (functions n ℓ) setting p fun κ => ε κ ^ m κ

/-- The bound of Theorem 6.2(b) is attained by classical queries. -/
def WhitenedCascadeIsTight : Prop :=
  ∀ setting sides n m ε, Parameters n m ε → HasComputableDigits n ε →
    (∃ π : Family _, π.IsPseudorandom (ciphers sides n) setting 0) →
    ∃ π : Family _, π.IsPseudorandom (ciphers sides n) setting ε ∧ ∃ p, IsClassicalTest n n p ∧
      (π.product m).whitenEnds.IsDistinguishedBy (ciphers sides n) setting (fun κ π => p κ π) fun κ => ε κ ^ m κ

/-- The bound of Theorem 6.3 is attained by classical queries. -/
def PlainCascadeIsTight : Prop :=
  ∀ sides n m ε, Parameters n m ε → HasComputableDigits n ε →
    (∃ π : Family _, π.IsPseudorandom (ciphers sides n) .nonUniform 0) →
    ∃ π : Family _, π.IsPseudorandom (ciphers sides n) .nonUniform ε ∧ ∃ p, IsClassicalTest n n p ∧
      (π.product m).IsDistinguishedBy (ciphers sides n) .nonUniform (fun κ π => p κ π) fun κ => cascadeBound (m κ) (ε κ)

end TwoWeak
