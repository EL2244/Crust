import RefutingSat.Encryption
import RefutingSat.Hints.FromHardness

/-!
# Random k-SAT at any polynomial density (Section 5.1 and Theorem 9.1(c))

The cipher needs only `n ^ (1 + ε)` clauses. Here it is the amount of hardness, and not the number of clauses, that makes the
hint problem hard.
-/

namespace RefutingSat

theorem encryption_from_any_width : EncryptionFromAnyWidth := by
  intro k ε pos σ half hard β lt
  obtain ⟨γ, above, below⟩ := exists_between (max_lt (by linarith : 1 < 2 * σ) lt)
  rw [max_lt_iff] at above
  exact ((encryption_from_refutation_and_hints k ε pos).2 σ (by linarith) hard).2 γ above.1
    (hints_from_any_width pos half hard below) β above.2

end RefutingSat
