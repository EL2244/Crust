import Bisection.Background.Acyclic
import Bisection.Transfer
import Bisection.Wave.Arccos
import Bisection.Wave.Field

/-! # Two rules that are analyzed by hand (Section 2 and Corollary 6.5)

Lyons's rule cuts an edge when the field has different signs at its ends. The majority rule cuts an edge no more often
than two adjacent edges have different colors. Both probabilities are arccosines of correlations (`Wave/Field.lean`). -/

noncomputable section

open Finset MeasureTheory Filter Real

namespace Bisection

/-- A rule is unbiased if reversing the signs of all the Gaussians almost surely reverses the color. -/
theorem bias_eq_zero_of_odd {col : Rule} (measurable : Measurable col)
    (odd : ∀ᵐ Z ∂gaussians Site, col (-Z) root = !col Z root) : bias col = 0 := by
  have red : MeasurableSet {Z | col Z root = true} := measurable.eval (a := root) (.singleton true)
  have symmetric : redProbability col = 1 - redProbability col := by
    rw [redProbability, ← probReal_compl_eq_one_sub red]
    conv_lhs => rw [← gaussians_map_neg, map_measureReal_apply (by fun_prop) red]
    exact measureReal_congr (Eventually.set_eq (odd.mono fun Z h => by simp [h]))
  rw [bias, abs_eq_zero]
  linarith

private theorem decide_neg_nonneg {x : ℝ} (ne : x ≠ 0) : decide (0 ≤ -x) = !decide (0 ≤ x) := by
  obtain h | h := lt_or_gt_of_ne ne <;> simp [h, h.le, not_le.2 h]

private theorem sqrt_two_gt : 1.41421 < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)

/-! ## Lyons's rule -/

theorem isLocalRule_lyonsRule (R : ℕ) : IsLocalRule R (lyonsRule R) where
  measurable := Measurable.of_eval fun v => (measurable_const.le' (measurable_wave R v)).decide
  commutes γ Z v := by simp only [lyonsRule, wave_map]
  dependsOn v _ _ same := congrArg (fun x : ℝ => decide (0 ≤ x)) (dependsOn_wave R v same)

theorem bias_lyonsRule (R : ℕ) : bias (lyonsRule R) = 0 :=
  bias_eq_zero_of_odd (isLocalRule_lyonsRule R).measurable <| (ae_wave_ne_zero R).mono fun Z ne => by
    simp only [lyonsRule, wave_neg, decide_neg_nonneg ne]

/-- The field at two neighbors has the correlation `√2 R / (1 + 3R/2)`. -/
theorem cutProbability_lyonsRule (R : ℕ) : cutProbability (lyonsRule R) = arccos (√2 * R / (1 + 3 / 2 * R)) / π := by
  simp only [← wave_signs_differ, cutProbability, lyonsRule, ne_eq, decide_eq_decide]

/-- **Lyons's rule** cuts fewer than 0.1623 edges per vertex in the limit. -/
theorem lyons_bound : LyonsBound := by
  refine ⟨fun R => ⟨isLocalRule_lyonsRule R, bias_lyonsRule R⟩, ?_, ?_⟩
  · rw [show 2 * √2 / 3 = √2 / (3 / 2) by ring]
    simpa only [cutProbability_lyonsRule, zero_add] using tendsto_arccos_ratio 0 (√2) 1 (d := 3 / 2) (by norm_num)
  · exact mul_arccos_lt 0.16995 (by norm_num) (by norm_num) (by linarith [sqrt_two_gt]) (by norm_num)

/-! ## The majority rule -/

/-- The color of the edge `uv`. -/
def edgeColor (R : ℕ) (Z : Site → ℝ) (u v : Vertex) : Bool := 0 ≤ wave R Z u + wave R Z v

theorem measurable_edgeColor (R : ℕ) (u v : Vertex) : Measurable fun Z => edgeColor R Z u v :=
  (measurable_const.le' ((measurable_wave R u).fun_add (measurable_wave R v))).decide

theorem edgeColor_map (R : ℕ) (γ : tree ≃g tree) (Z : Site → ℝ) (u v : Vertex) :
    edgeColor R (Z ∘ Site.map γ) u v = edgeColor R Z (γ u) (γ v) := by
  simp only [edgeColor, wave_map]

/-- A vertex is red if at least two of its three edges are. -/
theorem majorityRule_eq (R : ℕ) (Z : Site → ℝ) (v : Vertex) :
    majorityRule R Z v = decide (2 ≤ ∑ i, if edgeColor R Z (v.step i) v then 1 else 0) := by
  simp only [majorityRule, edgeColor, ncard_neighbors, card_filter, decide_eq_true_eq]

theorem isLocalRule_majorityRule (R : ℕ) : IsLocalRule (R + 1) (majorityRule R) where
  measurable := Measurable.of_eval fun v => by
    simp only [majorityRule_eq]
    exact (Measurable.of_discrete (f := fun c : Fin 3 → Bool => decide (2 ≤ ∑ i, if c i then 1 else 0))).fun_comp
      (Measurable.of_eval fun i => measurable_edgeColor R (v.step i) v)
  commutes γ Z v := by
    simp only [majorityRule_eq, edgeColor_map, map_step,
      Equiv.sum_comp (turn γ v) fun i => if edgeColor R Z ((γ v).step i) (γ v) then 1 else 0]
  dependsOn v Z Z' same := by
    have field (u) (near : tree.dist v u ≤ 1) : wave R Z u = wave R Z' u :=
      dependsOn_wave R u fun s near' =>
        same s ((v.dist_triangle u _).trans ((Nat.add_le_add near near').trans_eq (add_comm 1 R)))
    have edge (i) : edgeColor R Z (v.step i) v = edgeColor R Z' (v.step i) v := by simp [edgeColor, field]
    simp only [majorityRule_eq, edge]

theorem bias_majorityRule (R : ℕ) : bias (majorityRule R) = 0 := by
  refine bias_eq_zero_of_odd (isLocalRule_majorityRule R).measurable ?_
  filter_upwards [ae_all_iff.2 (ae_edge_ne_zero R)] with Z ne
  have edge (i) : edgeColor R (-Z) (root.step i) root = !edgeColor R Z (root.step i) root := by
    simp only [edgeColor, wave_neg, ← neg_add, decide_neg_nonneg (ne i)]
  simp only [majorityRule_eq, edge, Fin.sum_univ_three]
  grind

/-- A cut edge is in the minority at one of its two ends. Two adjacent edges differ when exactly one of the two is in
the minority at their common end. By symmetry, all these minorities are equally likely. -/
theorem cutProbability_majorityRule_le (R : ℕ) : cutProbability (majorityRule R) ≤
    (gaussians Site).real {Z | edgeColor R Z (root.step 0) root ≠ edgeColor R Z (root.step 1) root} := by
  have rule := isLocalRule_majorityRule R
  let minority (u v : Vertex) := {Z | edgeColor R Z u v ≠ majorityRule R Z v}
  have measurable : MeasurableSet (minority (root.step 1) root) :=
    ((measurable_edgeColor R _ _).eq rule.measurable.eval).not.setOf
  calc cutProbability (majorityRule R)
    _ ≤ (gaussians Site).real (minority root' root) + (gaussians Site).real (minority root root') := by
      refine le_trans (measureReal_mono fun Z cut => ?_) (measureReal_union_le _ _)
      have : edgeColor R Z root' root = edgeColor R Z root root' := by simp only [edgeColor, add_comm]
      simp only [minority, Set.mem_union, Set.mem_ofPred_eq] at cut ⊢
      grind
    _ = (gaussians Site).real (minority (root.step 0) root) + (gaussians Site).real (minority (root.step 1) root) := by
      obtain ⟨γ, head, tail⟩ := exists_automorphism_of_adj (root.adj_step 1) (root.adj_step 0).symm
      rw [← gaussians_real_comp (Site.map_injective γ) measurable]
      simp only [minority, Set.mem_ofPred_eq, edgeColor_map, rule.commutes, head, tail, root'_eq]
    _ = _ := by
      rw [← measureReal_union (Set.disjoint_left.2 fun Z => ?_) measurable]
      refine congrArg _ (Set.ext fun Z => ?_)
      all_goals
        simp only [minority, Set.mem_union, Set.mem_ofPred_eq, majorityRule_eq, Fin.sum_univ_three]
        grind

/-- The sums on two adjacent edges have a correlation that tends to `(1 + 2√2) / 4`, which bounds the number of edges
per vertex that the majority rule cuts in the limit. -/
theorem eventually_cutProbability_majorityRule_lt {c : ℝ} (above : 3 / (2 * π) * arccos ((1 + 2 * √2) / 4) < c) :
    ∀ᶠ R in atTop, 3 / 2 * cutProbability (majorityRule R) < c := by
  have slope : 3 + 2 * √2 ≠ 0 := by positivity
  have correlation : (11 / 4 + 2 * √2) / (3 + 2 * √2) = (1 + 2 * √2) / 4 := by
    rw [div_eq_iff slope]
    linear_combination -mul_self_sqrt zero_le_two
  have limit := tendsto_arccos_ratio (1 / 4) (11 / 4 + 2 * √2) 2 slope
  rw [correlation] at limit
  filter_upwards [limit.eventually_lt_const above, eventually_ge_atTop 1] with R below pos
  have cut := cutProbability_majorityRule_le R
  simp only [edgeColor, ne_eq, decide_eq_decide, edge_signs_differ pos] at cut
  linarith

/-- **The majority rule** cuts fewer than 0.1404 edges per vertex when its radius is large. -/
theorem majority_bound : MajorityBound := by
  have small : 3 / (2 * π) * arccos ((1 + 2 * √2) / 4) < 0.1404 :=
    mul_arccos_lt 0.147 (by norm_num) (by norm_num) (by linarith [sqrt_two_gt]) (by norm_num)
  exact ⟨fun R => ⟨isLocalRule_majorityRule R, bias_majorityRule R⟩,
    eventually_atTop.1 (eventually_cutProbability_majorityRule_lt small)⟩

/-- **Corollary 6.5.** The majority rule, transferred from the tree, bisects all large cubic multigraphs with
`0.1404 N` edges. -/
theorem bisections_by_hand : BisectionsByHand := by
  obtain ⟨R, small⟩ := majority_bound.2
  refine tree_is_worst_case _ _ (isLocalRule_majorityRule R) _ ?_
  rw [bias_majorityRule, add_zero]
  exact small R le_rfl

end Bisection
