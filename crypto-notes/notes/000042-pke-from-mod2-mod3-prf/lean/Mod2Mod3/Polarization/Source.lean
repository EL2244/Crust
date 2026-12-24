import Mod2Mod3.Polarization.TwoWeights
import Shared.Complexity.Definitions.Bits

/-! # Sources

A source is a random bit together with what an observer sees. Its bias, overlap and entropy are the sums of these measures
over all that she may see. -/

noncomputable section
namespace Mod2Mod3
open Complexity Finset

/-- The joint distribution of a view and a bit. -/
structure Source : Type 1 where
  View : Type
  [fintype : Fintype View]
  weight : View → F2 → ℝ
  nonneg : ∀ v x, 0 ≤ weight v x
  total : ∑ v, (weight v 0 + weight v 1) = 1

attribute [instance] Source.fintype

namespace Source
variable (S : Source) {φ ψ : ℝ → ℝ → ℝ}

/-- The sum of a measure over all views. -/
def sum (φ : ℝ → ℝ → ℝ) : ℝ := ∑ v, φ (S.weight v 0) (S.weight v 1)

theorem sum_add : (S.sum fun a b => φ a b + ψ a b) = S.sum φ + S.sum ψ := sum_add_distrib

theorem sum_const_mul (t : ℝ) : (S.sum fun a b => t * φ a b) = t * S.sum φ := (mul_sum ..).symm

theorem sum_total : (S.sum fun a b => a + b) = 1 := S.total

theorem sum_mono (le : ∀ a b, 0 ≤ a → 0 ≤ b → φ a b ≤ ψ a b) : S.sum φ ≤ S.sum ψ :=
  sum_le_sum fun v _ => le _ _ (S.nonneg v 0) (S.nonneg v 1)

/-- Twice the statistical distance of the bit from uniform, given the view. -/
def bias : ℝ := S.sum Weights.bias

/-- The Bhattacharyya parameter. It bounds the error of the best guess at the bit. -/
def overlap : ℝ := S.sum Weights.overlap

/-- The entropy of the bit given the view, in bits. -/
def entropy : ℝ := S.sum Weights.entropy

theorem bias_nonneg : 0 ≤ S.bias := sum_nonneg fun _ _ => Weights.bias_nonneg ..

theorem overlap_nonneg : 0 ≤ S.overlap := sum_nonneg fun _ _ => Weights.overlap_nonneg ..

theorem entropy_nonneg : 0 ≤ S.entropy := sum_nonneg fun v _ => Weights.entropy_nonneg (S.nonneg v 0) (S.nonneg v 1)

theorem entropy_le_one : S.entropy ≤ 1 := (S.sum_mono fun _ _ => Weights.entropy_le).trans_eq S.sum_total

theorem entropy_le_overlap : S.entropy ≤ 3 * S.overlap :=
  (S.sum_mono fun _ _ => Weights.entropy_le_overlap).trans_eq (S.sum_const_mul 3)

theorem le_entropy_add_bias : 1 ≤ S.entropy + S.bias :=
  S.sum_total.ge.trans ((S.sum_mono fun _ _ => Weights.le_entropy_add_bias).trans_eq S.sum_add)

theorem overlap_add_bias_le : S.overlap + S.bias ≤ 3 / 2 :=
  S.sum_add.ge.trans <| (S.sum_mono fun _ _ => Weights.overlap_add_bias_le).trans_eq (by rw [sum_const_mul, sum_total, mul_one])

/-! ## Two independent copies -/

/-- The sum over the views of two independent copies. -/
def sum₂ (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ := S.sum fun a b => S.sum (Φ a b)

variable {Φ Ψ : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem sum₂_add : (S.sum₂ fun a b c d => Φ a b c d + Ψ a b c d) = S.sum₂ Φ + S.sum₂ Ψ := by
  simp only [sum₂, sum, sum_add_distrib]

theorem sum₂_mono (le : ∀ a b c d, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → Φ a b c d ≤ Ψ a b c d) : S.sum₂ Φ ≤ S.sum₂ Ψ :=
  S.sum_mono fun a b ha hb => S.sum_mono fun c d => le a b c d ha hb

theorem sum₂_mul : (S.sum₂ fun a b c d => φ a b * ψ c d) = S.sum φ * S.sum ψ := (sum_mul_sum ..).symm

theorem sum₂_either : (S.sum₂ fun a b c d => φ a b * (c + d) + (a + b) * φ c d) = 2 * S.sum φ := by
  rw [sum₂_add, sum₂_mul, sum₂_mul, sum_total]
  ring

theorem sum₂_union :
    (S.sum₂ fun a b c d => φ a b * (c + d) + (a + b) * φ c d - φ a b * φ c d) = S.sum φ * (2 - S.sum φ) := by
  rw [mul_sub, mul_comm _ 2, ← sum₂_either, ← sum₂_mul]
  simp only [sum₂, sum, sum_sub_distrib]

end Source
end Mod2Mod3
