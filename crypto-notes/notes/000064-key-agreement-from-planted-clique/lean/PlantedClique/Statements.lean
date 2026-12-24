import PlantedClique.Definitions.Graphs
import PlantedClique.Definitions.Time
import PlantedClique.Definitions.Tensors

/-!
# The results of "Key Agreement from Planted Clique"

Key agreement is defined in `Shared.Cryptography.Definitions.KeyAgreement`. The parties are Turing machines without
advice, and the eavesdropper is a Boolean circuit that sees all messages. The level `Polynomially` asks for negligible
error, and negligible advantage for every circuit of polynomial size. The proofs are put together in `Main.lean`.
-/

namespace PlantedClique

open Complexity Cryptography Filter

/-! ## Key agreement from planted clique -/

/-- **Theorem 1.2.** Under the planted clique assumption, for every computable, non-decreasing, unbounded χ two parties
can agree on a secret bit in polynomial time and at most χ(λ) messages. -/
def KeyAgreementFromPlantedClique : Prop :=
  PlantedCliqueAssumption → ∀ χ : ℕ → ℕ, Computable χ → Monotone χ → Tendsto χ atTop atTop →
    KeyAgreementIn χ Polynomially

/-- **Independent copies give a longer key** (Section 1). The same number of messages suffices for a key of λ bits.
Here λ is `n`, and each secret and message has one part for each copy. -/
def LongerKeys : Prop :=
  ∀ χ, KeyAgreementIn χ Polynomially →
    ∃ (a b m : ℕ → ℕ) (P : ∀ n, Protocol (Fin n → Str (a n)) (Fin n → Str (b n)) (Fin n → Str (m n)) (Str n)),
      Protocol.IsEfficient P ∧ (∀ n, (P n).messages ≤ χ n) ∧
      Polynomially fun n S ε => (P n).error ≤ ε ∧ (P n).Secure S ε

/-- **More messages for the parties, a larger exponent for Eve** (Sections 1 and 4.4). For every C, some constant number
of messages lets parties that take time O(λ) defeat every eavesdropper of size λ^C. The error and her advantage are at
most λ^(-C). -/
def AnyPolynomialGap : Prop :=
  PlantedCliqueAssumption → ∀ C : ℕ, ∃ messages : ℕ,
    KeyAgreementInTime (fun n => n) (fun _ => messages) (AtSize (· ^ C))

/-! ## What the assumption gives -/

/-- **Theorem 10.2,** which the paper quotes from its companion (note 000188). Faintly planted sets are hard to find in hypergraphs of
every order. -/
def SubhypergraphsAreHard : Prop :=
  PlantedCliqueAssumption → ∀ P : ℕ, 2 ≤ P → ∀ δ : ℝ, 0 < δ → ∀ C : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (n : ℝ) ^ (-δ) → ∀ s : ℕ, (n : ℝ) ^ (1 / 3 : ℝ) ≤ s → s ≤ √n / Real.log n →
      ¬Findable (withDenseSubhypergraph P n θ) s (n ^ C) 0.95

/-- **Lemma 10.7 and its converse.** The assumption says exactly that the exponent for finding cliques of size up to ε√N
grows without bound as ε → 0. -/
def AssumptionIffNearThreshold : Prop :=
  PlantedCliqueAssumption ↔ ∀ C : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ᶠ N : ℕ in atTop, ∀ κ : ℕ, 1 ≤ κ → κ ≤ ε * √N → ¬Findable (withClique N) κ (N ^ C) 0.9

/-- **Theorem 10.9.** No single exponent is enough to count every pattern, or even to be slightly correlated with its
count. -/
def SomePatternIsHard : Prop :=
  PlantedCliqueAssumption → ∀ C : ℕ, ∃ v ≥ 1, ∀ᶠ m in atTop, ∃ H : Pattern v, H.IsHard C m

/-! ## Tensor PCA

The exponent 10 below is the paper's, but it says nothing about the merits of a protocol: any polynomial-time key
agreement attains it when it is run at a root of λ, and that is how it is proved here. -/

/-- **Theorem 14.1.** If tensor PCA is hard up to its threshold at every order, two parties can agree on a secret bit in
time O(λ^10) and at most χ(λ) messages. -/
def KeyAgreementFromTensorPca : Prop :=
  TensorPcaAssumption → ∀ χ : ℕ → ℕ, Computable χ → Monotone χ → Tendsto χ atTop atTop →
    KeyAgreementInTime (· ^ 10) χ Polynomially

/-- **Theorem 1.3 of the companion note.** If planted cliques are hard to find, then tensor PCA is hard up to its
threshold at every order. This makes Theorem 14.1 a second proof of the main theorem. -/
def TensorPcaFromPlantedClique : Prop := PlantedCliqueAssumption → TensorPcaAssumption

/-- **Corollary 14.2.** Theorem 1.2 holds with parties that take time O(λ^10). -/
def TimedKeyAgreementFromPlantedClique : Prop :=
  PlantedCliqueAssumption → ∀ χ : ℕ → ℕ, Computable χ → Monotone χ → Tendsto χ atTop atTop →
    KeyAgreementInTime (· ^ 10) χ Polynomially

/-- **Section 14.1.** The proof of Theorem 14.1 uses only these two consequences of the hardness of tensor PCA. -/
def TwoConsequences : Prop := TensorPcaAssumption → HardAtOddOrders ∧ HardNearThreshold

/-- **Lemma 14.10.** No single exponent is enough to contract every network. The tensors have the side m = n^(30k²) that
the protocol uses. -/
def SomeContractionIsHard : Prop :=
  HardAtOddOrders → HardNearThreshold → ∀ C : ℕ, 10 ≤ C → ∃ k ≥ 4, Even k ∧
    ∀ᶠ n : ℕ in atTop, ∃ H : Network k, H.IsHard C (n ^ (30 * k ^ 2))

end PlantedClique
