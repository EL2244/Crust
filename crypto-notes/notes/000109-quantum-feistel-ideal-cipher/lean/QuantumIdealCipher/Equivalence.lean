import QuantumIdealCipher.Equivalence.Feistel
import QuantumIdealCipher.MerkleDamgard
import QuantumIdealCipher.Gates

/-! # The three ideal models are equivalent

The Feistel network leads from a random oracle to an ideal cipher, fixing the key leads on to a random permutation, and
an iterated hash function leads back (`MerkleDamgard`). Going round this triangle gives all the other arrows.

| Files | What they show |
|-|-|
| `PlainModels`, `Words`, `Evaluating`, `Adaptive` | Constructions have reversible circuits. |
| `PrivateCipher`, with its folder | A universal simulator may have an ideal cipher of its own. |
| `Stateless`, `Restrictions` | So a construction may ignore some keys or some inputs. |
| `Rewriting`, `Feistel` | Thirteen rounds on one random oracle give an ideal cipher. | -/

noncomputable section
namespace QuantumIdealCipher

theorem feistel_strongly_indifferentiable : FeistelStronglyIndifferentiable := fun _ enough _ name κ =>
  ⟨computed_namedFeistel κ name, namedFeistel_stronglyIndifferentiable κ feistel_universal enough name.injective⟩

theorem feistel_preserves_security : FeistelPreservesSecurity := fun r enough k name κ =>
  (feistel_strongly_indifferentiable r enough k name κ).2.preservesSecurity

/-- **A random oracle gives an ideal cipher,** by thirteen rounds with names of four bits. -/
theorem oracle_yields_cipher (κ ℓ : Polynomial ℕ) (long : ∀ᶠ n in Filter.atTop, κ.eval n + n + 4 ≤ ℓ.eval n) :
    (oracleModel ℓ).Yields (cipherModel κ) := by
  obtain ⟨name⟩ : Nonempty (Fin 13 ↪ Word 4) := Function.Embedding.nonempty_of_card_le (by simp)
  exact (oracle_yields_rounds κ ℓ 4 long).trans ⟨_, feistel_strongly_indifferentiable 13 le_rfl 4 name κ⟩

theorem models_equivalent : ModelsEquivalent := by
  intro κ ℓ long
  have feistel := oracle_yields_cipher κ ℓ long
  have fixKey := cipher_yields_permutation κ
  have hashing := permutation_yields_oracle ℓ
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨feistel.trans (fixKey.trans hashing), feistel, feistel.trans fixKey⟩,
    ⟨fixKey.trans hashing, fixKey.trans (hashing.trans feistel), fixKey⟩,
    ⟨hashing, hashing.trans feistel, hashing.trans (feistel.trans fixKey)⟩⟩

theorem equivalent_in_games : EquivalentInGames := by
  intro κ ℓ long models A memA B memB
  have onStrings : ∀ A ∈ models, A.OnStrings := by
    simp only [models, List.forall_mem_cons]
    exact ⟨inferInstance, inferInstance, inferInstance, nofun⟩
  have := onStrings A memA
  have := onStrings B memB
  obtain ⟨build, computed, secure⟩ := models_equivalent κ ℓ long A memA B memB
  exact ⟨build, computed, secure.preservesSecurity⟩

end QuantumIdealCipher
