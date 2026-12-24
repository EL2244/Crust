import Shared.Probability.Entropy.Fano
import Shared.LinearAlgebra.Numerical

/-!
# The index function needs a long one-way message
-/

namespace LowDegreeSharing

open Real

/-- Alice holds `N` bits and Bob an index, and they share randomness. If Bob can find the indexed bit from one message
of Alice's with error at most `1/16`, then the message has at least `N / 2` bits. -/
theorem index_needs_long_message {R Message : Type} [Finite R] [Nonempty R] [Finite Message] {N : ℕ}
    (alice : (Fin N → Bool) → R → Message) (bob : Fin N → Message × R → Bool)
    (right : ∀ D y, ((unif R).pr fun ρ => bob y (alice D ρ, ρ) ≠ D y) ≤ 1 / 16) :
    N / 2 ≤ logb 2 (Nat.card Message) := by
  rcases N.eq_zero_or_pos with rfl | pos
  · simpa using logb_two_natCast_nonneg _
  have : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  have := Fintype.ofFinite Message
  set μ := (unif (Fin N → Bool)).prod (unif R) with hμ
  -- For a uniform database, little entropy is left in it once the message and the randomness are known.
  have fano := μ.fano_bits (ε := 1 / 16) Fintype.card_bool (fun y ω => ω.1 y) (fun ω => (alice ω.1 ω.2, ω.2)) bob
    (Law.ex_le_const _ fun y => by rw [hμ, Law.pr_prod]; exact Law.ex_le_const _ fun D => right D y) (by norm_num)
  have total : μ.entropy = N + (unif R).entropy := by
    rw [hμ, Law.entropy_prod, Law.entropy_unif (Fin N → Bool), ← logb_two_two_pow N]
    simp
  have known := μ.entropy_pair_le (fun ω => alice ω.1 ω.2) Prod.snd
  have message := (μ.map fun ω => alice ω.1 ω.2).entropy_le_logb_card
  have small : binaryEntropy (1 / 16) ≤ 1 / 2 := by numerical
  rw [Law.condEntropy, μ.entropy_map_of_injective fun a b h =>
    Prod.ext (congrArg (·.1) h) (congrArg (·.2.2) h), Fintype.card_fin] at fano
  rw [show μ.map Prod.snd = unif R from Law.prod_map_snd _ _] at known
  rw [Nat.card_eq_fintype_card]
  linarith [mul_le_mul_of_nonneg_left small N.cast_nonneg]

end LowDegreeSharing
