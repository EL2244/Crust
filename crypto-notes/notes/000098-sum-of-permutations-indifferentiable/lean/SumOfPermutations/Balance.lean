import SumOfPermutations.Weights

/-!
# The weights use every output once, on average (Sections 3.1 and 9.1)

The security proof uses only the equations (9.1) and (9.2). This file confirms their meaning for two permutations: they
are the two conditions (3.1) and (3.2), for a flat histogram.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open scoped BigOperators
variable {Γ : Graph} {T : Table Γ} {α : Γ.V → ℝ} {h : Γ.Z → ℝ}

/-- In the bipartite case, let `ζ = ±1` tell the sides apart. An average over neighbors is an average over the other
side. -/
theorem Graph.exists_sides (bipartite : Γ.t = 1) : ∃ ζ : Γ.V → ℝ, (∀ v, ζ v * ζ v = 1) ∧ (∀ v z, ζ (Γ.mate v z) = -ζ v) ∧
    ∀ (f : Γ.V → ℝ) v, 𝔼 z, f (Γ.mate v z) = (𝔼 u, f u) - ζ v * 𝔼 u, ζ u * f u := by
  obtain ⟨-, side, adjacent⟩ := Γ.kind.resolve_right fun h => by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Γ.V → ℝ, ∀ v, ζ v = if side v then 1 else -1 := ⟨_, fun _ => rfl⟩
  refine ⟨ζ, fun v => by rw [hζ]; split_ifs <;> norm_num, fun v z => ?_, fun f v => mul_left_cancel₀ Γ.d_pos.ne' ?_⟩
  · rw [hζ, hζ, Bool.eq_not_of_ne ((adjacent _ v).1 ⟨z, rfl⟩)]
    cases side v <;> simp
  · have other : univ.image (Γ.mate v) = univ.filter (side · ≠ side v) := Finset.ext fun u => by simpa using adjacent u v
    have term (u : Γ.V) : (if side u ≠ side v then f u else 0) = (f u - ζ v * (ζ u * f u)) / 2 := by
      rw [hζ, hζ]
      cases side u <;> cases side v <;> simp
    rw [← Γ.sum_Z, ← sum_image fun _ _ _ _ h => Γ.mate_injective v h, other, sum_filter, Γ.sum_V, Γ.d_eq, bipartite]
    simp only [term, ← expect_div, expect_sub_distrib, ← mul_expect]
    push_cast
    ring

namespace Table

/-- `r(z) = 1 - t(z)`: the number of inputs of color `z` outside the table, if the histogram were flat. -/
def remaining (T : Table Γ) (z : Γ.Z) : ℝ := 1 - (T.filter (·.color = z)).card

theorem sum_remaining (bipartite : Γ.t = 1) (φ : Γ.Z → ℝ) :
    ∑ z, T.remaining z / Γ.L * φ z = (𝔼 z, φ z) - (∑ e ∈ T, φ e.color) / Γ.L := by
  have fibers : ∑ e ∈ T, φ e.color = ∑ z, (T.filter (·.color = z)).card * φ z := by
    simp only [← sum_fiberwise' T Entry.color φ, sum_const, nsmul_eq_mul]
  have L := Γ.L_pos
  simp only [remaining, div_mul_eq_mul_div, ← sum_div, sub_mul, one_mul, sum_sub_distrib, ← fibers]
  rw [Γ.sum_Z, Γ.d_eq, bipartite]
  push_cast
  field_simp
  ring

namespace Weights
variable (hw : T.Weights α h) (hT : T.Valid) (sparse : T.θ ≤ 1 / 128) (bipartite : Γ.t = 1)

include bipartite in
private theorem demand_eq (v : Γ.V) :
    T.demand α h v = 1 - T.θ - (𝔼 z, α (Γ.mate v z)) + ∑ z, T.remaining z / Γ.L * (h z * α (Γ.mate v z)) := by
  simp only [sum_remaining bipartite, demand, sub_mul, one_mul, expect_sub_distrib]
  ring

include hw in
private theorem h_mul_conv (z : Γ.Z) : h z * Γ.conv α α z = 1 - 2 * (1 - T.θ - 𝔼 v, α v) * h z := by
  have expand : Γ.conv (fun v => 1 - α v) (fun v => 1 - α v) z = 1 - 2 * (𝔼 v, α v) + Γ.conv α α z := by
    simp only [Graph.conv, sub_mul, mul_sub, one_mul, mul_one, expect_sub_distrib, Fintype.expect_const, Γ.expect_mate]
    ring
  have := hw.h_eq z
  rw [expand] at this
  linarith

include hw hT sparse bipartite

/-- The weights average `1 - θ` on each side, which is 1 on its unused outputs. -/
theorem averages : 𝔼 v, α v = 1 - T.θ ∧ ∀ v, 𝔼 z, α (Γ.mate v z) = 1 - T.θ := by
  obtain ⟨ζ, square, flips, neighbors⟩ := Γ.exists_sides bipartite
  -- Multiply (9.2) by any function `f`, and average.
  have averaged (f : Γ.V → ℝ) :
      (1 - T.θ - 𝔼 v, α v) * (𝔼 v, f v * α v) + (𝔼 v, ζ v * α v) * (𝔼 v, f v * ζ v * α v) +
        ∑ z, T.remaining z / Γ.L * (h z * 𝔼 v, f v * (α v * α (Γ.mate v z))) =
      (𝔼 v, f v) - 𝔼 v, if v ∈ T.used then f v else 0 := by
    have point (v : Γ.V) : f v - (if v ∈ T.used then f v else 0) = f v * (α v * T.demand α h v) := by
      split_ifs with hv
      exacts [by rw [hw.α_used v hv]; ring, by rw [hw.α_eq v hv]; ring]
    rw [← expect_sub_distrib]
    simp only [point, demand_eq bipartite, neighbors α]
    generalize (𝔼 v, α v) = a, (𝔼 v, ζ v * α v) = b
    simp only [mul_expect, ← expect_sum_comm, ← expect_add_distrib, mul_add, mul_sum]
    exact expect_congr rfl fun v _ => congrArg₂ _ (by ring) (sum_congr rfl fun z _ => by ring)
  -- With `f = ζ`, the two sides have the same average.
  have odd (z : Γ.Z) (f : Γ.V → ℝ) (even : ∀ v, f (Γ.mate v z) = f v) : 𝔼 v, ζ v * f v = 0 := by
    have := Γ.expect_mate z fun v => ζ v * f v
    simp only [flips, even, neg_mul, expect_neg_distrib] at this
    linarith
  have used : (𝔼 v, if v ∈ T.used then ζ v else 0) = 0 := by simp [expect_eq_sum_div_card, hT.sum_used, flips]
  have total : 𝔼 v, ζ v = 0 := by simpa using odd default (fun _ => 1) fun _ => rfl
  have equal : 𝔼 v, ζ v * α v = 0 := by
    have := averaged ζ
    simp only [fun z => odd z (fun v => α v * α (Γ.mate v z)) fun v => by simp [mul_comm], used, total, square, one_mul,
      mul_zero, sum_const_zero] at this
    exact (mul_eq_zero.1 (by linarith : (1 - T.θ) * (𝔼 v, ζ v * α v) = 0)).resolve_left (by linarith)
  -- With `f = 1`, the defect of that average, times a number near `-1`, is zero.
  have mean : 𝔼 v, α v = 1 - T.θ := by
    have := averaged fun _ => 1
    have conv := h_mul_conv hw
    simp only [Graph.conv] at conv
    simp only [one_mul, equal, conv, sum_remaining bipartite, ← pr_unif_eq_expect, hT.pr_used, expect_sub_distrib,
      Fintype.expect_const, ← mul_expect, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, sub_div, mul_div_assoc,
      show T.card / Γ.L = T.θ from rfl] at this
    have α_le : 𝔼 v, α v ≤ 1.04 := expect_le univ_nonempty fun v _ => by
      by_cases hv : v ∈ T.used
      exacts [by linarith [hw.α_used v hv], by linarith [(abs_le.1 (hw.α_near v hv)).2]]
    have h_ge : 0.98 ≤ 𝔼 z, h z := le_expect univ_nonempty fun z _ => by linarith [(abs_le.1 (hw.h_near z)).1]
    have table : (∑ e ∈ T, h e.color) / Γ.L ≤ 2 * T.θ := by
      rw [θ, ← mul_div_assoc, mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact div_le_div_of_nonneg_right (sum_le_sum fun e _ => by linarith [(abs_le.1 (hw.h_near e.color)).2]) Γ.L_pos.le
    have defect : (1 - T.θ - 𝔼 v, α v) * ((𝔼 v, α v) - 2 * (𝔼 z, h z) + 2 * ((∑ e ∈ T, h e.color) / Γ.L)) = 0 := by linarith
    linarith [(mul_eq_zero.1 defect).resolve_right (by linarith)]
  exact ⟨mean, fun v => by rw [neighbors, equal, mean]; ring⟩

/-- **(3.1).** Each input gets one pair. The sum meets every edge twice, once from each end. -/
theorem one_pair (z : Γ.Z) : (∑ v, α v * α (Γ.mate v z) * h z / Γ.L) / 2 = 1 := by
  have conv := h_mul_conv hw z
  have L := Γ.L_pos
  rw [(hw.averages hT sparse bipartite).1, Graph.conv] at conv
  rw [Γ.sum_V, ← expect_div, ← expect_mul]
  field_simp
  linarith

/-- **(3.2).** On average, each unused output goes to one of the remaining inputs. -/
theorem one_input {v : Γ.V} (hv : v ∉ T.used) : ∑ z, T.remaining z * (α v * α (Γ.mate v z) * h z / Γ.L) = 1 := by
  rw [← hw.α_eq v hv, demand_eq bipartite, (hw.averages hT sparse bipartite).2, sub_self, zero_add, mul_sum]
  exact sum_congr rfl fun z _ => by ring

end Weights
end Table
end SumOfPermutations
