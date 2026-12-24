import OneInstance.Definitions.Scheme
import Shared.Probability.Basic

/-!
# An eavesdropper of unbounded cost
-/

namespace OneInstance
open Cryptography

/-- She searches for any secret key that goes with the public key, and decrypts with it. -/
theorem Parameters.exists_eavesdropper (P : Parameters) {δ : ℝ}
    (correct : ∀ keys ∈ P.scheme.gen.support, ∀ μ, P.scheme.error keys μ ≤ δ) :
    ∃ E : P.Eavesdropper 1, 1 - δ ≤ P.finds E := by
  let key (pk : P.PublicKey) : P.SecretKey := Classical.epsilon fun sk => (pk, sk) ∈ P.scheme.gen.support
  refine ⟨fun view => .pure fun _ => (P.scheme.dec (key view.1) view.2).getD default, Law.const_le_ex _ fun μ => ?_⟩
  simp only [Encryption.view, Law.pr_bind, Law.ex_bind, Law.ex_map]
  refine Law.const_le_ex_support _ fun keys mem => ?_
  have rarely := correct (keys.1, key keys.1)
    (Classical.epsilon_spec (p := fun sk => (keys.1, sk) ∈ P.scheme.gen.support) ⟨keys.2, mem⟩) μ
  rw [Encryption.error, Law.pr_not] at rarely
  refine (sub_le_comm.1 rarely).trans (Law.pr_le_ex _ (fun _ => Law.pr_nonneg _ _) fun c right => ?_)
  exact (Law.pr_eq_one_iff.2 fun guess mem => ⟨0, by
    rw [Law.support_pure, Finset.mem_singleton] at mem
    rw [mem, show P.scheme.dec (key keys.1) c = some μ from right]; rfl⟩).ge

end OneInstance
