import Shared.Cryptography.Levels

/-! # From every inverse polynomial to one negligible function -/

namespace SemiHonest
open Cryptography Filter

/-- If the error `κ⁻ᶜ` can be achieved for every `c` and all large `κ`, then a negligible error can be achieved. At each `κ` take
the best exponent below `κ`. -/
theorem exists_negligible {Achieves : ℕ → ℝ → Prop} (always : ∀ κ, ∃ δ, 0 ≤ δ ∧ Achieves κ δ)
    (eventually : ∀ c : ℕ, ∀ᶠ κ : ℕ in atTop, Achieves κ (1 / κ ^ (c + 1))) :
    ∃ δ, Negligible δ ∧ ∀ κ, Achieves κ (δ κ) := by
  have best (κ n : ℕ) : ∃ δ, 0 ≤ δ ∧ Achieves κ δ ∧ ∀ c < n, Achieves κ (1 / κ ^ (c + 1)) → δ ≤ 1 / κ ^ (c + 1) := by
    induction n with
    | zero => simpa using always κ
    | succ n ih =>
      obtain ⟨δ, nonneg, good, least⟩ := ih
      simp only [Nat.forall_lt_succ_right]
      by_cases h : Achieves κ (1 / κ ^ (n + 1)) → δ ≤ 1 / κ ^ (n + 1)
      · exact ⟨δ, nonneg, good, least, h⟩
      · rw [Classical.not_imp, not_le] at h
        exact ⟨_, by positivity, h.1, fun c lt hc => h.2.le.trans (least c lt hc), fun _ => le_rfl⟩
  choose δ nonneg good least using fun κ => best κ κ
  refine ⟨δ, negligible_def.2 fun c => ?_, good⟩
  filter_upwards [eventually c, eventually_ge_atTop (c + 1)] with κ hκ large
  have : (1 : ℝ) ≤ κ := by exact_mod_cast (by omega : 1 ≤ κ)
  rw [abs_of_nonneg (nonneg κ)]
  exact (least κ c large hκ).trans (one_div_pow_le_one_div_pow_of_le this c.le_succ)

end SemiHonest
