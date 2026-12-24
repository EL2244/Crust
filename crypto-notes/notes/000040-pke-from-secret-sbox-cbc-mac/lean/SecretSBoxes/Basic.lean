import SecretSBoxes.Definitions
import Shared.Complexity.Bits.Basic
import Shared.Probability.Basic

/-! # Words and samples -/

namespace SecretSBoxes
open Complexity Filter

section Words
variable {w : ℕ}

theorem N_pos (w : ℕ) : 0 < N w := Nat.two_pow_pos w

theorem one_le_N (w : ℕ) : (1 : ℝ) ≤ N w := by exact_mod_cast N_pos w

theorem card_word (w : ℕ) : Fintype.card (Word w) = N w := by simp

attribute [scoped simp] ZModModule.add_self add_add_cancel_right add_add_cancel_left

theorem Word.add_eq_iff {u v x : Word w} : u + v = x ↔ v = u + x := by rw [← eq_neg_add_iff_add_eq, ZModModule.neg_eq_self]

end Words

section Samples
variable {X Y : Type} [Finite X] [Nonempty X] (f : X → Y) {M M' : ℕ}

theorem pr_samples (E : (Fin M → X × Y) → Prop) :
    (samples f M).pr E = (unif (Fin M → X)).pr fun x => E fun i => (x i, f (x i)) := rfl

theorem samples_eq_iid (M : ℕ) : samples f M = (law fun x => (x, f x)).iid (Fin M) :=
  law_pi_eq_pi fun (_ : Fin M) (x : X) => (x, f x)

/-- Any `M'` distinct places in a list of samples hold a list of samples. -/
theorem samples_sublist {e : Fin M' → Fin M} (he : Function.Injective e) :
    ((samples f M).map fun data i => data (e i)) = samples f M' := by
  rw [samples_eq_iid, samples_eq_iid]
  exact Law.pi_map_comp _ he

end Samples

/-- An event of probability `1 / n` is missed in `k n` trials with probability at most `1 / 2 ^ k`. -/
theorem never_happens_le {n k M : ℕ} (pos : 0 < n) (enough : k * n ≤ M) : (1 - 1 / n : ℝ) ^ M ≤ 1 / 2 ^ k := by
  have one_le : (1 : ℝ) ≤ n := Nat.one_le_cast.2 pos
  have nonneg : (0 : ℝ) ≤ 1 - 1 / n := sub_nonneg.2 (div_le_one_of_le₀ one_le n.cast_nonneg)
  have half : (1 - 1 / n : ℝ) ^ n ≤ 1 / 2 := (Real.one_sub_div_pow_le_exp_neg one_le).trans Real.exp_neg_one_lt_half.le
  refine (pow_le_pow_of_le_one nonneg (sub_le_self _ (by positivity)) enough).trans ?_
  rw [pow_mul', ← one_div_pow]
  exact pow_le_pow_left₀ (pow_nonneg nonneg n) half k

end SecretSBoxes
