import Bisection.Background.Balls
import Bisection.Rule.Field

/-! # Truncating the series (the end of the proof of Proposition 7.1)

The terms from `2 ^ 18` on have a tiny variance, and the noise at a vertex rarely brings the field that close to a
threshold. So leaving them out is unlikely to change any label, even in a large ball. -/

open Finset Function MeasureTheory
open scoped ENNReal

namespace Bisection

/-- There are three thresholds between the labels, and the noise at a vertex has density less than 4. -/
theorem stdNormal_labelOf_ne_le (a b : ℝ) :
    stdNormal.real {z | labelOf (a + σ * z) ≠ labelOf (b + σ * z)} ≤ 12 * |b - a| := by
  wlog le : a ≤ b generalizing a b
  · simpa only [ne_comm, abs_sub_comm] using this b a (le_of_not_ge le)
  let crosses (t : ℝ) : Set ℝ := Set.Ioc (8 * (t - b)) (8 * (t - a))
  have rare (t : ℝ) : stdNormal.real (crosses t) ≤ 4 * (b - a) := by
    have lipschitz := (abs_normalCDF_sub_le (8 * (t - b)) (8 * (t - a))).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) two_pos two_le_sqrt_two_pi)
    rw [abs_le, abs_of_nonneg (by linarith)] at lipschitz
    rw [stdNormal_real_Ioc (by linarith)]
    linarith
  have same_side {t z : ℝ} (h : z ∉ crosses t) : a + σ * z ≤ t ↔ b + σ * z ≤ t := by
    simp only [crosses, Set.mem_Ioc, not_and_or, not_lt, not_le, σ] at h ⊢
    constructor <;> intro <;> rcases h with h | h <;> linarith
  have covered : {z | labelOf (a + σ * z) ≠ labelOf (b + σ * z)} ⊆
      crosses (-(115 / 64)) ∪ crosses (-0.0319) ∪ crosses (115 / 64) := fun z differ => by
    by_contra outside
    simp only [Set.mem_union, not_or] at outside
    exact differ (by simp only [labelOf, same_side outside.1.1, same_side outside.1.2, same_side outside.2])
  rw [abs_of_nonneg (sub_nonneg.2 le)]
  refine (measureReal_mono covered).trans ((measureReal_union_le _ _).trans ?_)
  linarith [measureReal_union_le (μ := stdNormal) (crosses (-(115 / 64))) (crosses (-0.0319)), rare (-(115 / 64)),
    rare (-0.0319), rare (115 / 64)]

/-- The series does not read the variables at the vertices. -/
theorem fieldTerm_update_vertex [DecidableEq Site] (Z : Site → ℝ) (w : Vertex) (z : ℝ) (k : ℕ)
    (u : Vertex) (i : Fin 3) :
    fieldTerm k (branchVariables (update Z (.vertex w) z) u i) = fieldTerm k (branchVariables Z u i) := by
  induction k generalizing u i with
  | zero => simp [fieldTerm, branchVariables, BranchSite.place]
  | succ k ih => exact congrArg₂ (fun a b => β * (a + b)) (ih _ (i + 1)) (ih _ (i + 2))

/-- If the rest of the series has standard deviation at most `ε`, then leaving it out changes a given label with
probability at most `36 ε`. -/
theorem label_changes_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (small : (1 - τ ^ 2) ^ n ≤ ε ^ 2) (w : Vertex) :
    (gaussians Site).real {Z | labelsOf (field Z n) Z w ≠ idealLabels Z w} ≤ 36 * ε := by
  classical
  have rest (i : Fin 3) :
      ∫⁻ Z, .ofReal |idealField Z (w.step i) i - field Z n (w.step i) i| ∂gaussians Site ≤ .ofReal ε := by
    simp only [field_eq_partialField]
    exact lintegral_abs_gaussian_le
      ((hasLaw_remainder n).fun_comp (hasLaw_gaussians_comp (BranchSite.place_injective _ i))) hε small
  have event : MeasurableSet {Z | labelsOf (field Z n) Z w ≠ idealLabels Z w} :=
    ((measurable_labels n).eval.eq measurable_idealLabels.eval).not.setOf
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ = ∫⁻ Z, stdNormal {z | labelOf (∑ i, field Z n (w.step i) i + σ * z) ≠
        labelOf (∑ i, idealField Z (w.step i) i + σ * z)} ∂gaussians Site := by
        rw [gaussians_apply_update (Site.vertex w) event]
        simp only [Set.mem_ofPred_eq, idealLabels, labelsOf, field_eq_partialField, partialField, idealField,
          branchField, fieldTerm_update_vertex, update_self]
    _ ≤ ∫⁻ Z, .ofReal 12 * ∑ i, .ofReal |idealField Z (w.step i) i - field Z n (w.step i) i| ∂gaussians Site := by
        refine lintegral_mono fun Z => ?_
        dsimp only
        rw [← ofReal_measureReal, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ((stdNormal_labelOf_ne_le _ _).trans ?_)
        rw [← sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ .ofReal 12 * ∑ _i : Fin 3, .ofReal ε := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun _ _ => by fun_prop]
        exact mul_le_mul' le_rfl (sum_le_sum fun i _ => rest i)
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hε, ← ENNReal.ofReal_mul (by norm_num), Fin.sum_univ_three]
        congr 1
        ring

/-- With `2 ^ 18` terms, all labels within distance 300 of a vertex are those of the whole series, except with
probability `10⁻¹²`. -/
theorem truncation (v : Vertex) :
    (gaussians Site).real {Z | ∃ w, tree.dist v w ≤ 300 ∧ labelsOf (field Z (2 ^ 18)) Z w ≠ idealLabels Z w} ≤
      1 / 10 ^ 12 := by
  have small : (1 - τ ^ 2) ^ 2 ^ 18 ≤ ((1 / 3) ^ 256) ^ 2 := by
    have nonneg : 0 ≤ ((1 - τ ^ 2) ^ 256) ^ 2 := sq_nonneg _
    rw [show 2 ^ 18 = 256 * 2 * 256 * 2 from rfl, pow_mul, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg nonneg _) (pow_le_pow_left₀ nonneg (by norm_num [τ]) _) _
  generalize 2 ^ 18 = n at small
  have few : (#(v.ball 300) : ℝ) ≤ 3 * (2 ^ 150) ^ 2 := by
    rw [← pow_mul]
    exact_mod_cast v.card_ball_le (150 * 2)
  calc _ = (gaussians Site).real {Z | ∃ w : v.ball 300, labelsOf (field Z n) Z w ≠ idealLabels Z w} := by
        simp only [Subtype.exists, Vertex.mem_ball, exists_prop]
    _ ≤ ∑ _w : v.ball 300, 36 * (1 / 3 : ℝ) ^ 256 :=
        (measureReal_exists_le _).trans (sum_le_sum fun w _ => label_changes_le (by positivity) small w)
    _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right few (by positivity)).trans (by norm_num)

/-- **It is enough to analyze the whole series.** An event that depends on the colors near one vertex loses at most
`10⁻¹²` of its probability when the series is truncated. -/
theorem ideal_le_minSumRule {P : (Vertex → Bool) → Prop} {v : Vertex} {r k : ℕ}
    (near : DependsOn P {w | tree.dist v w ≤ r}) (short : r + k ≤ 300) :
    (gaussians Site).real {Z | P (coloring (idealLabels Z) k)} ≤
      (gaussians Site).real {Z | P (minSumRule (2 ^ 18) k Z)} + 1 / 10 ^ 12 := by
  have rare := truncation v
  generalize 2 ^ 18 = n at rare
  refine le_trans (measureReal_mono fun Z holds => ?_) ((measureReal_union_le _ _).trans (add_le_add le_rfl rare))
  refine Classical.or_iff_not_imp_right.2 fun agree => Eq.mpr (near fun u hu => ?_) holds
  refine dependsOn_coloring k u fun w hw => by_contra fun differ => agree ⟨w, ?_, differ⟩
  exact (Vertex.dist_triangle v u w).trans ((Nat.add_le_add hu hw).trans short)

end Bisection
