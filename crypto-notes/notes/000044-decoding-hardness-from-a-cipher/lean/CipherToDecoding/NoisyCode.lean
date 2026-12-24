import CipherToDecoding.Cipher.Relation
import CipherToDecoding.Statements

/-!
# Lemma 8.2 in the form of `Statements.lean`
-/

namespace CipherToDecoding
open Complexity

theorem cipher_is_noisy_code : CipherIsNoisyCode := fun E R₁ R₂ split => by
  obtain ⟨ψ, -, balanced, relation⟩ := E.exists_noisy_relation split
  refine ⟨ψ, balanced, fun T fits => ?_⟩
  obtain ⟨feat, circuit, relation⟩ := relation T (Fin (E.n ^ (3 * 2 ^ R₂) * 2 ^ T)) (by omega) (Fintype.card_fin _).ge
  exact ⟨_, le_rfl, feat, (HasCirc.pi_const circuit).mono (by rw [Fintype.card_fin]), relation⟩

end CipherToDecoding
