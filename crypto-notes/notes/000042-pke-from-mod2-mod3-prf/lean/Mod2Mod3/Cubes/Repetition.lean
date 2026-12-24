import Shared.Probability.Uniform

/-! # Repeating an experiment until it succeeds -/

namespace Mod2Mod3

/-- An event of probability 1/T is missed by Tk independent trials with probability at most 2^-k. -/
theorem pr_misses_le {Ω : Type} [Finite Ω] [Nonempty Ω] {E : Ω → Prop} {T k N : ℕ} (pos : 0 < T)
    (often : 1 / (T : ℝ) ≤ (unif Ω).pr E) (many : T * k ≤ N) :
    ((unif (Fin N → Ω)).pr fun ω => ∀ i, ¬E (ω i)) ≤ 1 / 2 ^ k := by
  have nonneg : 0 ≤ 1 - (unif Ω).pr E := sub_nonneg.2 (Law.pr_le_one ..)
  have half : (1 - (unif Ω).pr E) ^ T ≤ 1 / 2 :=
    calc _ ≤ (1 - 1 / T : ℝ) ^ T := by gcongr
      _ ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (Nat.one_le_cast.2 pos)
      _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le
  rw [pr_unif_forall (¬E ·), Law.pr_not, Fintype.card_fin, ← one_div_pow]
  calc _ ≤ (1 - (unif Ω).pr E) ^ (T * k) := pow_le_pow_of_le_one nonneg (sub_le_self _ (Law.pr_nonneg ..)) many
    _ ≤ _ := by rw [pow_mul]; gcongr

end Mod2Mod3
