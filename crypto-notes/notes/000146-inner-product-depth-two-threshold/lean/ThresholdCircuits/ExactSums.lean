import ThresholdCircuits.Statements
import Shared.LinearAlgebra.OperatorNorm

/-!
# The theorem on crossings for exact sums

The theorem on crossings asks for integer entries, but it tolerates an error. So we round the entries of the networks.
The exact sum becomes a binary expansion with a single digit and a small error, and we take `θ = 1/2`.
-/

noncomputable section

namespace ThresholdCircuits

open Filter Topology Matrix

namespace Network

variable {ι : Type} {input output : ι → Plane} (G : Network input output)

/-- Multiply every entry by `m`, and round it down. -/
def rounded (m : ℕ) : Network input output := { G with entry := fun v z x y => ⌊m * G.entry v z x y⌋ }

theorem tendsto_floor_div (a : ℝ) : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ⌊m * a⌋) atTop (𝓝 a) := by
  have lower := (tendsto_const_div_atTop_nhds_zero_nat (-1)).const_add a
  rw [add_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with m hm <;> have pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  · rw [le_inv_mul_iff₀ pos, mul_add, mul_div_cancel₀ _ pos.ne']
    linarith [Int.lt_floor_add_one (m * a)]
  · exact (inv_mul_le_iff₀ pos).2 (Int.floor_le _)

/-- Up to scale, the rounded networks converge to the given one. -/
theorem tendsto_rounded : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ ^ G.nodes • (G.rounded m).value) atTop (𝓝 G.value) := by
  refine tendsto_pi_nhds.2 fun y => tendsto_pi_nhds.2 fun x => ?_
  refine (tendsto_finsetSum _ fun z _ => tendsto_finsetProd _ fun v _ => tendsto_floor_div _).congr fun m => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  rfl

end Network

open scoped Norms.L2Operator in
/-- **The theorem on crossings for exact sums.** -/
theorem CrossingTheorem.exact_sums (crossing : CrossingTheorem) : CrossingCannotBeShortened := by
  intro X L₁ saving D G coefficient connected short sum
  let Y (m : ℕ) : X.Operator ℝ := ∑ i, (coefficient i * (m : ℝ)⁻¹ ^ (G i).nodes) • ((G i).rounded m).value
  have limit : Tendsto Y atTop (𝓝 1) := by
    simpa only [Y, sum, mul_smul] using
      tendsto_finsetSum Finset.univ fun i _ => (G i).tendsto_rounded.const_smul (coefficient i)
  obtain ⟨m, close⟩ : ∃ m, (1 - Y m).opNorm ≤ 1 / 32 := by
    simpa only [opNorm_eq_norm, norm_sub_rev] using
      ((tendsto_iff_norm_sub_tendsto_zero.1 limit).eventually_le_const (u := 1 / 32) (by norm_num)).exists
  have bounded : (Y m).opNorm ≤ 2 := by
    have := opNorm_sub_opNorm_le (Y m) 1
    rw [opNorm_one, opNorm_sub_comm] at this
    linarith
  have small : 4 * (2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 32) ^ (1 - 1 / 2 : ℝ) ≤ 1 := by
    rw [sub_half, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul two_pos.le]
    linarith [Real.sqrt_le_iff.2 (show 0 ≤ (1 / 4 : ℝ) ∧ 2 * (1 / 32) ≤ (1 / 4 : ℝ) ^ 2 by norm_num)]
  have bound := crossing X L₁ saving D 1 (fun i => (G i).rounded m) (fun _ => 1) (fun _ => Y m) 2 (1 / 32) (1 / 2)
    connected (fun i => ⟨fun _ _ _ _ => ⟨_, rfl⟩, short i⟩) (by simp)
    (fun _ => (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨_, rfl⟩) (by simpa using bounded) (by simpa using close)
    one_le_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) small
  linarith

end ThresholdCircuits
