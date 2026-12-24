import ManyRounds.Cipher.FourRounds
import ManyRounds.Cipher.RandomMatrices
import ManyRounds.Cipher.Shifts
import ManyRounds.Encryption

/-! # Public-key encryption from any number of rounds of secret S-boxes

This file imports the proofs of all the statements in `ManyRounds.Statements`.

* `SumOfProducts`: a wide enough cipher is a short sum of products, however many rounds it has.
* `HintProblem`: untouched entries of its S-boxes give circular security.
* `Encryption`: these are the two ingredients that the scheme of *Three XORs and an AND Gate* needs.
* The folder `Cipher` has the facts about the cipher itself: random matrices, the attack on four rounds, and what
  another round does. -/

namespace ManyRounds
open Filter

theorem ImpliesPublicKeys.of_stronger {Weak Strong : ℕ → ℕ → Prop} (h : ImpliesPublicKeys Weak)
    (implies : ∀ u Z, Strong u Z → Weak u Z) : ImpliesPublicKeys Strong where
  polynomial secure := h.polynomial fun J => (secure J).mono fun u => implies u _
  subexponential ε pos secure := h.subexponential ε pos (secure.mono fun u => implies u _)

/-- **Theorem 1.1** is the case of Theorem 8.2 in which the Latin square is that of the shifts. -/
theorem encryption_from_any_number_of_rounds : Statements.EncryptionFromAnyNumberOfRounds := by
  intro r rounds θ pos small
  filter_upwards [encryption_from_any_latin_squares r rounds θ pos small] with D general odd
  exact general.of_stronger fun u Z ⟨K, M, suitable, secure⟩ => exists_secure_design odd suitable secure

end ManyRounds
