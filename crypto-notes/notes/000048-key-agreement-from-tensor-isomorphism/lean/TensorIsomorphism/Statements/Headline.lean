import TensorIsomorphism.Definitions.Assumptions

/-!
# Key agreement from tensors, codes and forms

These statements say that protocols exist. They do not mention ladders, and they rest on `Definitions/Conventions` and
`Definitions/Assumptions` alone. The variable `𝒜` ranges over classical and quantum adversaries. What the printed
protocols cost on objects of side `n` is in `Statements/PartTwo`.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Filter

/-- **Theorem 1.1.** Fix a finite field. If decisional tensor isomorphism holds for every sequence of the formats
`(n₁, n₂, n)` with `n ≤ n₁ < 2 n` and `n ≤ n₂ ≤ 2 n`, then there is key agreement with `O(n³)` classical messages. -/
def KeysFromTensors : Prop :=
  ∀ (𝒜 : Adversaries) (F : GF), TensorAssumption 𝒜 F → KeyAgreement 𝒜 fun n => 3 * n ^ 3 + 3

/-- **Codes** (Example 8.1, asymptotically). Decisional code equivalence gives key agreement with `2 (n - k) + 3`
messages. The field and the dimension are efficient functions of the length, and `q ^ (k - n)` is negligible. The
intended range is `5 ≤ q ≤ poly(n)`, with `k` and `n - k` proportional to `n`. -/
def KeysFromCodes : Prop :=
  ∀ (𝒜 : Adversaries) (F : ℕ → GF) (k : ℕ → ℕ), PolyTime F → PolyTime k → (∀ᶠ n in atTop, 1 ≤ k n) →
    (Negligible fun n => 1 / ((F n).q : ℝ) ^ (n - k n)) →
    (Polynomially fun n => DCE 𝒜 (F n) (k n) n) → KeyAgreement 𝒜 fun n => 2 * (n - k n) + 3

/-- **Forms** (Theorem 8.3, asymptotically). The analogue of Theorem 1.1 holds for each of the three types of form. For
symmetric matrices the intended `q` is odd. -/
def KeysFromForms : Prop :=
  ∀ (𝒜 : Adversaries) (F : GF) (τ : FormType),
    (∀ k v : ℕ → ℕ, (∀ n, (k n, v n) ∈ formFormats n) → Polynomially fun n => DFI 𝒜 F τ (k n) (v n)) →
    ∃ c, KeyAgreement 𝒜 fun n => c * n ^ 3 + c

end TensorIsomorphism
