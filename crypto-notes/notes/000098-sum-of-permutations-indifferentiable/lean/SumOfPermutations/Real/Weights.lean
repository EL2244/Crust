import SumOfPermutations.Real.Fresh
import SumOfPermutations.Real.Influence
import SumOfPermutations.Convolution

/-!
# The weights of the real world (Section 10.3)

An input takes an edge in proportion to the probability that both its ends are free. These two events are almost
independent, so the real world, like the simulator, chooses an edge in proportion to a product of two weights.
-/

noncomputable section
namespace SumOfPermutations.View
open Finset Placement
open scoped BigOperators

/-- If two functions agree up to a small relative error, then after normalization they agree up to about twice that
error. -/
private theorem normalized_near {ι : Type} [Fintype ι] {a b : ι → ℝ} {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 0.01)
    (near : ∀ i, |a i - b i| ≤ 0.495 * δ * b i) (total : 0 < ∑ i, b i) (i : ι) :
    ∃ ζ, |ζ| ≤ δ ∧ a i = (1 + ζ) * ((∑ i, a i) * b i / ∑ i, b i) := by
  have ratio {a b : ℝ} (h : |a - b| ≤ 0.495 * δ * b) : ∃ ξ, |ξ| ≤ 0.495 * δ ∧ a = (1 + ξ) * b := by
    rcases lt_or_ge 0 b with hb | hb
    · exact ⟨(a - b) / b, by rwa [abs_div, abs_of_pos hb, div_le_iff₀ hb], by field_simp; ring⟩
    · have := mul_le_mul_of_nonneg_left hb pos.le
      exact ⟨0, by rw [abs_zero]; linarith, by linarith [(abs_le.1 h).1, (abs_le.1 h).2]⟩
  obtain ⟨ξ, hξ, one⟩ := ratio (near i)
  obtain ⟨ξ', hξ', all⟩ := @ratio (∑ i, a i) (∑ i, b i) (by
    rw [← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => near i))
  have large : 0.99 ≤ 1 + ξ' := by linarith [(abs_le.1 hξ').1]
  have positive : 0 < 1 + ξ' := by linarith
  refine ⟨(ξ - ξ') / (1 + ξ'), ?_, by rw [one, all]; field_simp; ring⟩
  rw [abs_div, abs_of_pos positive, div_le_iff₀ positive]
  linarith [abs_sub ξ ξ', mul_le_mul_of_nonneg_left large pos.le]

namespace Early
variable {Γ : Graph} {s : View Γ} {P : Params Γ} (hs : s.Early P)
include hs

/-- `β(v)` is the probability that `v` is not covered, times a factor just above 1. -/
theorem exists_β_eq : ∃ ρ, 1 ≤ ρ ∧ ρ ≤ 1 + 1.02 * P.σ ∧ ρ * (Γ.L - s.size) = (1 - s.table.θ) * Γ.L ∧
    ∀ v, s.β v = ρ * s.meanCovered (outside v) := by
  have pos := hs.remaining_pos
  have le : (s.table.card : ℝ) ≤ s.size := Nat.cast_le.2 (Nat.le_add_right _ _)
  refine ⟨(Γ.L - s.table.card) / (Γ.L - s.size), (one_le_div pos).2 (by linarith), (div_le_iff₀ pos).2 ?_, ?_,
    fun v => by rw [β, hs.pr_free]⟩
  · linarith [hs.size_add_one_le, mul_le_mul_of_nonneg_left hs.le_remaining P.σ_pos.le, mul_pos P.σ_pos Γ.L_pos,
      Nat.cast_nonneg (α := ℝ) s.table.card]
  · rw [div_mul_cancel₀ _ pos.ne', sub_mul, one_mul, Table.θ, div_mul_cancel₀ _ Γ.L_pos.ne']

theorem β_used {v : Γ.V} (hv : v ∈ s.table.used) : s.β v = 0 := by
  simp [β, hs.pr_free, mean, outside_covered hv]

theorem β_near {v : Γ.V} (hv : v ∉ s.table.used) : |s.β v - 1| ≤ 1.02 * P.σ := by
  obtain ⟨ρ, low, high, -, β_eq⟩ := hs.exists_β_eq
  have nonneg : 0 ≤ s.meanCovered (outside v) := Law.ex_nonneg _ _ fun _ => outside_nonneg _ _
  have le_one : s.meanCovered (outside v) ≤ 1 := Law.ex_le_const _ fun _ => outside_le_one _ _
  have likely : 1 - 1.016 * P.σ ≤ s.meanCovered (outside v) :=
    (sub_le_sub_left (sum_hit_le hs.few.le v) 1).trans_eq (mean_outside (room_pos hs.few.le) hv).symm
  rw [β_eq, abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right low nonneg, P.σ_pos]
  · linarith [mul_le_mul_of_nonneg_left le_one (zero_le_one.trans low)]

theorem expect_β : 𝔼 v, s.β v = 1 - s.table.θ := by
  obtain ⟨ρ, -, -, scale, β_eq⟩ := hs.exists_β_eq
  apply mul_left_cancel₀ (mul_pos two_pos Γ.L_pos).ne'
  rw [← Γ.sum_V]
  simp only [β_eq, ← mul_sum, hs.sum_mean_outside]
  linarith

theorem expect_β_mate (v : Γ.V) : |(𝔼 z, s.β (Γ.mate v z)) - (1 - s.table.θ)| ≤ 1 / Γ.L := by
  have error : Γ.d * ((𝔼 z, s.β (Γ.mate v z)) - (1 - s.table.θ)) = (Γ.t - 1) * (1 - s.table.θ - s.β v) := by
    obtain ⟨ρ, -, -, scale, β_eq⟩ := hs.exists_β_eq
    rw [mul_sub, ← Γ.sum_Z, Γ.d_eq]
    simp only [β_eq, ← mul_sum, mean, ← Law.ex_sum]
    rw [Law.ex_congr_support _ fun f hf => (hs.balanced hf).neighbors v, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
    linear_combination Γ.t * scale
  have small : |1 - s.table.θ - s.β v| ≤ 1 := by
    have := s.table.θ_nonneg
    have := hs.θ_le
    have := P.σ_le
    by_cases hv : v ∈ s.table.used
    · exact abs_le.2 ⟨by linarith [hs.β_used hv], by linarith [hs.β_used hv]⟩
    · exact abs_le.2 ⟨by linarith [(abs_le.1 (hs.β_near hv)).2], by linarith [(abs_le.1 (hs.β_near hv)).1]⟩
  refine le_trans ((le_div_iff₀' Γ.d_pos).2 ?_) (one_div_le_one_div_of_le Γ.L_pos Γ.L_le_d)
  rw [← abs_of_pos Γ.d_pos, ← abs_mul, error, abs_mul]
  rcases Γ.t_cases with t | t <;> norm_num [t, small]

/-- Since `β` has average `1 - θ`, its convolution can be written in terms of `b = 1 - β`. -/
theorem conv_β_eq (z : Γ.Z) :
    Γ.conv s.β s.β z = 1 - 2 * s.table.θ + Γ.conv (fun v => 1 - s.β v) (fun v => 1 - s.β v) z := by
  simp only [Graph.conv, mul_sub, sub_mul, mul_one, one_mul, expect_sub_distrib, Fintype.expect_const, Γ.expect_mate z s.β,
    hs.expect_β]
  ring

theorem conv_β_near (z : Γ.Z) : |Γ.conv s.β s.β z - 1| ≤ 0.024 := by
  have square (v) : (1 - s.β v) ^ 2 ≤ (if v ∈ s.table.used then 1 else 0) + 0.008 ^ 2 := by
    split_ifs with hv
    · norm_num [hs.β_used hv]
    · rw [zero_add, ← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hs.β_near hv, P.σ_le]) 2
  have mean_square := (unif Γ.V).ex_mono square
  rw [Law.ex_add, ← Law.pr_eq, hs.table.pr_used, Law.ex_const] at mean_square
  have conv := Γ.abs_conv_le (fun v => 1 - s.β v) (fun v => 1 - s.β v) z
  rw [← sq, rms_sq, abs_le] at conv
  rw [hs.conv_β_eq, abs_le]
  constructor <;> linarith [conv.1, conv.2, hs.θ_le, P.σ_le, s.table.θ_nonneg]

theorem conv_β_pos (z : Γ.Z) : 0 < Γ.conv s.β s.β z := by linarith [(abs_le.1 (hs.conv_β_near z)).1]

/-- (10.6): the real weights satisfy the simulator's first equation exactly. -/
theorem g_eq (z : Γ.Z) : s.g z * (1 - 2 * s.table.θ + Γ.conv (fun v => 1 - s.β v) (fun v => 1 - s.β v) z) = 1 := by
  rw [← hs.conv_β_eq, g, div_mul_cancel₀ _ (hs.conv_β_pos z).ne']

theorem g_near (z : Γ.Z) : |s.g z - 1| ≤ 0.025 := by
  have pos := hs.conv_β_pos z
  have near := hs.conv_β_near z
  rw [g, div_sub_one pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_sub_comm]
  linarith [(abs_le.1 near).1]

/-- **Lemma 10.4.** Given its color, the edge of an input is distributed almost as a product of weights. The factor 2 is
for the orientation. -/
theorem entryProb_near (free : s.CollisionFree P.μ) {x : Γ.X} (hx : x ∉ s.table.inputs) (v : Γ.V) (z : Γ.Z) :
    ∃ ζ, |ζ| ≤ P.δ ∧
      s.entryProb ⟨x, v, z⟩ = (1 + ζ) * (s.colorProb x z * (s.β v * s.β (Γ.mate v z) * s.g z) / (2 * Γ.L)) := by
  obtain ⟨c, proportional⟩ := hs.exists_entryProb_eq hx (s.hidden.erase (x, z))
  obtain ⟨ρ, low, -, -, β_eq⟩ := hs.exists_β_eq
  have alike : FewAlike P s.hidden := fun z => (Nat.le_add_left _ _).trans (free z).le
  have product (u) : |ρ ^ 2 * mean s.table.used (s.hidden.erase (x, z)) (vacant u z) - s.β u * s.β (Γ.mate u z)| ≤
      0.495 * P.δ * (s.β u * s.β (Γ.mate u z)) := by
    have near := mul_le_mul_of_nonneg_left (alike.mean_vacant_near hs.few (x, z) u z) (abs_nonneg (ρ ^ 2))
    rw [← abs_mul, abs_of_nonneg (sq_nonneg ρ)] at near
    simp only [β_eq, meanCovered]
    exact ((congrArg _ (by ring)).trans_le near).trans_eq (by rw [η, Params.δ]; ring)
  have total : ∑ u, s.β u * s.β (Γ.mate u z) = 2 * Γ.L * Γ.conv s.β s.β z := Γ.sum_V _
  obtain ⟨ζ, small, normalized⟩ := normalized_near P.δ_pos (P.δ_le.trans (by norm_num)) product
    (total ▸ mul_pos (mul_pos two_pos Γ.L_pos) (hs.conv_β_pos z)) v
  refine ⟨ζ, small, mul_left_cancel₀ (pow_pos (zero_lt_one.trans_le low) 2).ne' ?_⟩
  rw [total, ← mul_sum] at normalized
  simp only [colorProb_eq_sum_entryProb, proportional _ z rfl, ← mul_sum, g]
  linear_combination c * normalized

end Early
end SumOfPermutations.View
