import CircuitMinimization.Definitions
import Shared.Cryptography.PublicKey.Notions
import Shared.Cryptography.Sanity

/-! # A test of the definitions: security can fail -/

namespace CircuitMinimization
open Complexity Cryptography

/-- A scheme whose ciphertexts show the message at some position is not secure even against circuits of size 2. -/
theorem not_secure_if_message_shows (E : PolyTimeScheme) {t : ℕ} (j : Fin (E.cipherLength t))
    (shows : ∀ pk m, ((E.scheme t).enc pk m).map (· j) = .pure m) : ¬E.CcaSecure t 2 := fun ⟨_, secure⟩ => by
  have advantage := (Encryption.CCA.cpa (S := 1) secure).hides.one_le (D := fun seen : _ × Str _ => seen.2 j)
    (IsProj.hasCirc (by fun_prop)) fun m => by simp only [Encryption.view, Law.bind_map, Law.map_map, shows, Law.bind_const]
  norm_num at advantage

/-- A scheme that never decrypts is not secure, although it may hide its message perfectly. -/
theorem not_secure_if_nothing_decrypts (E : PolyTimeScheme) {t : ℕ} (rejects : ∀ sk c, (E.scheme t).dec sk c = none) :
    ¬E.CcaSecure t 2 := fun ⟨correct, _⟩ => by
  rw [Encryption.CorrectForMostKeys, Law.pr_eq_one _ fun k => ⟨0, by simp [Encryption.error, rejects]⟩] at correct
  norm_num at correct

end CircuitMinimization
