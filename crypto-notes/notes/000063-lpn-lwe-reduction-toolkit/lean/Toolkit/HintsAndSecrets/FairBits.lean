import Toolkit.Background
import Toolkit.Statements.HintsAndSecrets
/-! Vectors of zeros and ones, and vectors of fair bits. -/
namespace Toolkit
open Classical Law
variable {R n : Type} [Ring R]

/-- Every entry is `0` or `1`. -/
def IsBinary (s : n → R) : Prop := ∀ j, s j = 0 ∨ s j = 1

theorem mass_fairBit (x : R) : (inRing R fairBit).mass x = ((if 0 = x then 1 else 0) + if 1 = x then 1 else 0) / 2 := by
  simp [mass_def, pr, inRing, ex_interval, Finset.sum_range_succ, -Finset.sum_boole]

variable [Fintype n]

theorem fairBits_binary : ∀ s ∈ ((inRing R fairBit).iid n).support, IsBinary s := fun s possible j => by
  by_contra other
  refine mem_support.1 (mem_support_pi.1 possible j) ?_
  rw [mass_fairBit, ite_eq_right fun h => other (.inl h.symm), ite_eq_right fun h => other (.inr h.symm)]
  simp

theorem mass_fairBits_le [Nontrivial R] (s : n → R) : ((inRing R fairBit).iid n).mass s ≤ 2⁻¹ ^ Fintype.card n := by
  rw [mass_pi, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => mass_nonneg _ _) fun j _ => ?_
  rw [mass_fairBit]
  split_ifs with zero one
  · exact absurd (zero.trans one.symm) zero_ne_one
  all_goals norm_num

end Toolkit
