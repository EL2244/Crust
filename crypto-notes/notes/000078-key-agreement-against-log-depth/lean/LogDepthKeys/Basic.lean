import LogDepthKeys.Circuits.Depth
import Shared.Probability.Basic
import Shared.Probability.Part

/-! # Small facts about coins and about sizes -/

noncomputable section

namespace LogDepthKeys

open Complexity

section
variable {ι κ α : Type} [Finite ι] [Finite κ]

/-- Two groups of coins can be tossed one after the other. -/
theorem law_sumElim (F : (ι ⊕ κ → F2) → α) : law F = (unif (ι → F2)).bind fun r => law fun s => F (Sum.elim r s) :=
  (law_equiv (Equiv.sumArrowEquivProdArrow ι κ F2).symm F).symm.trans (law_prod _)

/-- Fresh coins do not change the probability of an event that reads only the old ones. -/
theorem pr_old_coins (E : (ι → F2) → Prop) :
    ((unif (ι ⊕ κ → F2)).pr fun r => E (r ∘ Sum.inl)) = (unif (ι → F2)).pr E :=
  pr_unif_comp (law_restrict Sum.inl_injective) E

end

/-! All sizes are bounded by powers of two, so that only their exponents have to be compared. -/

namespace Size

variable {m n a b c : ℕ}

theorem mono (h : n ≤ 2 ^ a) (hab : a ≤ b) : n ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)

theorem mul (hm : m ≤ 2 ^ a) (hn : n ≤ 2 ^ b) (h : a + b ≤ c) : m * n ≤ 2 ^ c :=
  mono ((Nat.mul_le_mul hm hn).trans (pow_add 2 a b).ge) h

theorem add (hm : m ≤ 2 ^ a) (hn : n ≤ 2 ^ b) (h : max a b < c) : m + n ≤ 2 ^ c :=
  mono ((Nat.add_le_add (mono hm (le_max_left a b)) (mono hn (le_max_right a b))).trans (Nat.two_pow_succ _).ge) h

theorem of_le (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le

end Size

end LogDepthKeys
