import SumOfPermutations.Real.Weights
import SumOfPermutations.Weights

/-!
# The equations are stable (Lemma 11.2)

While the table is sparse, the right sides of the equations hardly depend on the weights. Passing from the simulator's
weights to the real ones moves them by only a fraction `O(σ)` of the distance `ε` between the weights.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open scoped BigOperators
variable {Γ : Graph}

namespace Table
variable (T : Table Γ)

/-- The histogram `t` of the colors in the table, scaled so that its average is `θ`. -/
def histogram (z : Γ.Z) : ℝ := Γ.d / Γ.L * ∑ e ∈ T, if e.color = z then 1 else 0

theorem expect_histogram_mul (φ : Γ.Z → ℝ) : 𝔼 z, T.histogram z * φ z = (∑ e ∈ T, φ e.color) / Γ.L := by
  simp only [histogram, mul_assoc, ← mul_expect]
  rw [div_mul_eq_mul_div, ← Γ.sum_Z]
  simp only [sum_mul]
  rw [sum_comm]
  simp

theorem demand_eq (α : Γ.V → ℝ) (h : Γ.Z → ℝ) (v : Γ.V) :
    T.demand α h v = 1 - T.θ + Γ.A (fun z => h z - 1 - T.histogram z * h z) α v := by
  simp only [demand, Graph.A, sub_mul _ (T.histogram _ * _), mul_assoc, expect_sub_distrib, expect_histogram_mul, add_sub_assoc]

theorem opNorm_sub_histogram_le {φ ψ : Γ.Z → ℝ} {c : ℝ} (hψ : ∀ z, |ψ z| ≤ c) :
    (Γ.matrix fun z => φ z - T.histogram z * ψ z).opNorm ≤ (𝔼 z, |φ z|) + c * T.θ := by
  have nonneg (z : Γ.Z) : 0 ≤ T.histogram z :=
    mul_nonneg (div_pos Γ.d_pos Γ.L_pos).le (sum_nonneg fun _ _ => by positivity)
  refine (Γ.opNorm_sub_le _ _).trans (add_le_add (Γ.opNorm_le_expect_abs _) ((Γ.opNorm_le_expect_abs _).trans ?_))
  simp only [abs_mul, abs_of_nonneg (nonneg _), expect_histogram_mul, θ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((sum_le_sum fun e _ => hψ e.color).trans_eq (by simp [mul_comm])) Γ.L_pos.le

end Table

namespace View

/-- The distance between the simulator's weights and those of the real world. -/
def ε (s : View Γ) : ℝ := ‖fun v => s.table.α v - s.β v‖₂

namespace Early
variable {s : View Γ} {P : Params Γ} (hs : s.Early P)
include hs

theorem weights : s.table.Weights s.table.α s.table.h := hs.table.weights (hs.θ_le.trans P.σ_le)

/-! The ranges (10.7) of the four weights. -/

theorem abs_α_le (v : Γ.V) : |s.table.α v| ≤ 1.04 := by
  by_cases hv : v ∈ s.table.used
  · norm_num [hs.weights.α_used v hv]
  · linarith [abs_sub_abs_le_abs_sub (s.table.α v) 1, abs_one (α := ℝ), hs.weights.α_near v hv, hs.θ_le, P.σ_le]

theorem abs_β_le (v : Γ.V) : |s.β v| ≤ 1.008 := by
  by_cases hv : v ∈ s.table.used
  · norm_num [hs.β_used hv]
  · linarith [abs_sub_abs_le_abs_sub (s.β v) 1, abs_one (α := ℝ), hs.β_near hv, P.σ_le]

theorem abs_h_le (z : Γ.Z) : |s.table.h z| ≤ 1.02 := by
  linarith [abs_sub_abs_le_abs_sub (s.table.h z) 1, abs_one (α := ℝ), hs.weights.h_near z, hs.θ_le, P.σ_le]

theorem abs_g_le (z : Γ.Z) : |s.g z| ≤ 1.025 := by
  linarith [abs_sub_abs_le_abs_sub (s.g z) 1, abs_one (α := ℝ), hs.g_near z]

/-- The function `a + b = (1 - α) + (1 - β)` is small outside the used vertices. -/
theorem abs_deficits_le (v : Γ.V) : |2 - s.table.α v - s.β v| ≤ if v ∈ s.table.used then 2 else 6.02 * P.σ := by
  split_ifs with hv
  · simp [hs.weights.α_used v hv, hs.β_used hv]
  · have a := abs_le.1 (hs.weights.α_near v hv)
    have b := abs_le.1 (hs.β_near hv)
    exact abs_le.2 ⟨by linarith [hs.θ_le], by linarith [hs.θ_le]⟩

/-- The difference of (9.1) and (10.6) is `h - g = h g · ((α - β) * (a + b))`. -/
theorem abs_h_sub_g_le_conv (z : Γ.Z) : |s.table.h z - s.g z| ≤
    1.02 * 1.025 * |Γ.conv (fun v => s.table.α v - s.β v) (fun v => 2 - s.table.α v - s.β v) z| := by
  have squares : Γ.conv (fun v => s.table.α v - s.β v) (fun v => 2 - s.table.α v - s.β v) z =
      Γ.conv (1 - s.β ·) (1 - s.β ·) z - Γ.conv (1 - s.table.α ·) (1 - s.table.α ·) z +
        (Γ.conv (1 - s.β ·) (1 - s.table.α ·) z - Γ.conv (1 - s.table.α ·) (1 - s.β ·) z) := by
    simp only [Graph.conv, ← expect_sub_distrib, ← expect_add_distrib]
    exact expect_congr rfl fun v _ => by ring
  rw [Γ.conv_comm (1 - s.β ·) (1 - s.table.α ·)] at squares
  rw [show s.table.h z - s.g z = s.table.h z * s.g z * Γ.conv _ (fun v => 2 - s.table.α v - s.β v) z by
    rw [squares]; linear_combination s.g z * hs.weights.h_eq z - s.table.h z * hs.g_eq z, abs_mul, abs_mul]
  gcongr
  exacts [hs.abs_h_le z, hs.abs_g_le z]

/-- **Lemma 11.2,** first half. -/
theorem rms_h_sub_g_le : ‖fun z => s.table.h z - s.g z‖₂ ≤ 9 * P.σ * s.ε := by
  have small (v : Γ.V) : 𝔼 z, |2 - s.table.α (Γ.mate v z) - s.β (Γ.mate v z)| ≤ 8.02 * P.σ := by
    refine (expect_le_expect fun z _ => hs.abs_deficits_le _).trans ?_
    rw [← ex_unif_eq_expect, Law.ex_ite]
    linarith [hs.pr_used_neighbor_le v, mul_nonneg ((unif Γ.Z).pr_nonneg (Γ.mate v · ∈ s.table.used)) P.σ_pos.le]
  have conv : _ ≤ _ * s.ε := Γ.rms_conv_le _ (fun v => 2 - s.table.α v - s.β v) small
  refine (rms_le_mul_add (a := 1.02 * 1.025) (by norm_num) le_rfl fun z _ =>
    (hs.abs_h_sub_g_le_conv z).trans (add_zero _).ge).trans ?_
  linarith [mul_nonneg P.σ_pos.le (show 0 ≤ s.ε from rms_nonneg _ _)]

theorem abs_h_sub_g_le (z : Γ.Z) : |s.table.h z - s.g z| ≤ 0.2 * s.ε := by
  have small : ‖fun v => 2 - s.table.α v - s.β v‖₂ ≤ 0.19 := by
    refine (rms_mono (g := fun v => if v ∈ s.table.used then 2 else 0.05) fun v _ =>
      (hs.abs_deficits_le v).trans (le_trans (by split_ifs <;> linarith [P.σ_le]) (le_abs_self _))).trans
      (rms_le (by norm_num) ?_)
    simp only [ite_pow, Law.ex_ite, hs.table.pr_used]
    linarith [hs.θ_le, P.σ_le]
  have nonneg : 0 ≤ s.ε := rms_nonneg _ _
  have conv : _ ≤ s.ε * _ := Γ.abs_conv_le (fun v => s.table.α v - s.β v) (fun v => 2 - s.table.α v - s.β v) z
  linarith [hs.abs_h_sub_g_le_conv z, mul_le_mul_of_nonneg_left small nonneg]

/-- **Lemma 11.2,** second half. -/
theorem rms_demand_sub_le :
    ‖fun v => s.table.demand s.table.α s.table.h v - s.table.demand s.β s.g v‖₂ ≤ 13 * P.σ * s.ε := by
  have nonneg : 0 ≤ s.ε := rms_nonneg _ _
  have split (v : Γ.V) : s.table.demand s.table.α s.table.h v - s.table.demand s.β s.g v =
      Γ.A (fun z => s.table.h z - 1 - s.table.histogram z * s.table.h z) (fun v => s.table.α v - s.β v) v +
        Γ.A (fun z => s.table.h z - s.g z - s.table.histogram z * (s.table.h z - s.g z)) s.β v := by
    simp only [Table.demand_eq, add_sub_add_left_eq_sub, Graph.A, ← expect_sub_distrib, ← expect_add_distrib]
    exact expect_congr rfl fun z _ => by ring
  simp only [split]
  refine (rms_add_le _ _ _).trans ((add_le_add (Γ.rms_A_le (c := 3.52 * P.σ) (b := s.ε) _ _ ?_ le_rfl)
    (Γ.rms_A_le (c := 9.2 * P.σ * s.ε) (b := 1.008) _ _ ?_ ?_)).trans (by linarith [mul_nonneg P.σ_pos.le nonneg]))
  · refine (s.table.opNorm_sub_histogram_le hs.abs_h_le).trans ?_
    linarith [expect_le univ_nonempty fun z _ => hs.weights.h_near z, hs.θ_le]
  · refine (s.table.opNorm_sub_histogram_le hs.abs_h_sub_g_le).trans ?_
    linarith [(expect_abs_le_rms _).trans hs.rms_h_sub_g_le, mul_le_mul_of_nonneg_left hs.θ_le nonneg]
  · exact (rms_mono fun v _ => (hs.abs_β_le v).trans (le_abs_self _)).trans (by norm_num [abs_le])

end Early
end View
end SumOfPermutations
