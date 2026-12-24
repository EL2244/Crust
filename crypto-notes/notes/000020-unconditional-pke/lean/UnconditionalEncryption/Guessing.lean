import UnconditionalEncryption.Definitions
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Events

/-!
# A circuit that decrypts wins the game

This turns an attack into a bound on security. It also shows that the definition of security can fail.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity

/-- Suppose that `s` gates compute one bit of the message from the public key and the ciphertext. Then an adversary of `s` gates
always wins, by choosing the messages `0…0` and `1…1`. -/
theorem Scheme.not_secure_of_guess {ℓ s : ℕ} {S : Scheme ℓ} (i : Fin ℓ) {f : Str S.pkLength × Str S.ctLength → F2}
    (circuit : HasCirc f s) (right : ∀ x m y, f (S.publicKey x, S.encrypt (S.publicKey x) m y) = m i) {T ε : ℝ}
    (fits : s ≤ T) (small : ε < 1 / 2) : ¬S.Secure T ε := by
  have choosing : IsProj fun pk : Str S.pkLength => Sum.elim (Prod.fst : F2 × Fin ℓ → F2) pk := by fun_prop
  have reading : IsProj fun z : Fin S.pkLength ⊕ Fin S.ctLength → F2 => (fun j => z (.inl j), fun j => z (.inr j)) := by fun_prop
  have writing : IsProj fun (b : F2) (_ : Unit) => b := by fun_prop
  obtain ⟨first, chooses⟩ := hasCirc_iff_run.1 (choosing.hasCirc (s := 0))
  obtain ⟨second, guesses⟩ := hasCirc_iff_run.1 (writing.comp_circ (circuit.comp_proj reading))
  let A : BooleanAdversary S := ⟨S.pkLength, ⟨0, first⟩, ⟨s, second⟩⟩
  have wins (β x y) : A.output (S.publicKey x) (S.encrypt (S.publicKey x) (A.message (S.publicKey x) β) y) = β := by
    unfold BooleanAdversary.output BooleanAdversary.message Netlist.run
    simp only [A, chooses, guesses]
    exact right x (fun _ => β) y
  have size : A.size = s := zero_add s
  have advantage : A.advantage = 1 / 2 := by norm_num [BooleanAdversary.advantage, wins, Law.pr_true]
  exact fun secure => small.not_ge (advantage ▸ secure A (size ▸ fits))

end UnconditionalEncryption
