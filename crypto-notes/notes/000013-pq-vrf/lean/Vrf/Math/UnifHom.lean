import Vrf.Math.Bits
import Common.Tools.Law
import Common.Tools.Ratio
/-! # Uniform laws under onto additive maps, and sums of bit strings -/
noncomputable section
namespace Vrf.Math
open Common Classical
open scoped ENNReal

/-- An onto additive map sends the uniform law to the uniform law. -/
theorem unif_map_hom {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H] (φ : G →+ H) (h : Function.Surjective φ) :
    (unif G).map φ = unif H := by
  have key : ∀ y : H, (unif G).map φ y = (unif G).map φ 0 := fun y => by
    obtain ⟨g, rfl⟩ := h y
    rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight g)]
    simp
  ext y
  have s := ((unif G).map φ).tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl fun y _ => key y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
  rw [key, unif_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
/-- The same for means, with an offset. -/
theorem mean_unif_hom {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H] (φ : G →+ H) (h : Function.Surjective φ)
    (c : H) (g : H → ℝ≥0∞) : mean (unif G) (fun x => g (c + φ x)) = mean (unif H) g := by
  rw [← mean_unif_equiv (Equiv.addLeft c) g, ← unif_map_hom φ h, mean_map]; rfl

variable {n : ℕ}
theorem bits_add_self (x : Bits n) : x + x = 0 := funext fun i => CharTwo.add_self_eq_zero (x i)
theorem bits_neg (x : Bits n) : -x = x := funext fun i => CharTwo.neg_eq (x i)
theorem bits_add_eq_zero {x y : Bits n} : x + y = 0 ↔ x = y := by rw [add_eq_zero_iff_eq_neg, bits_neg]

end Vrf.Math
