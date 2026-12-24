import EarlyWarning.MergeTrees.Mass
import EarlyWarning.MergeTrees.Sums
import EarlyWarning.Tests

/-! # A bound for decoders that merge lists (Section 7) -/

noncomputable section
namespace EarlyWarning
open Matrix Merging WithLp

/-- The bound for one iteration with fixed coins is linear in its size. Add it up over the iterations, and average over the coins. -/
theorem merge_tree_bound : MergeTreeBound := by
  rintro Coins coins A H v d T ⟨iterations, found, depth, size⟩
  have union (l : List (MergeChoices H)) (depth : ∀ m ∈ l, m.tree.depth ≤ d) :
      ((χ v).pr fun e => ∃ m ∈ l, Sum.elim e 0 ∈ m.tree.list m.extend (H *ᵥ e)) ≤
        ((χ v).ex fun e => (l.map fun m => (m.tree.totalLength m.extend (H *ᵥ e) : ℝ)).sum) / 2 *
          ‖toLp (1 + 1 / d) (firstEntries v).mass‖ := by
    induction l with
    | nil => simp only [List.not_mem_nil, false_and, exists_false, Law.pr_false, List.map_nil, List.sum_nil, Law.ex_const, zero_div,
        zero_mul, le_refl]
    | cons m l ih =>
      rw [List.forall_mem_cons] at depth
      simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons, Law.ex_add]
      rw [add_div, add_mul]
      exact (Law.pr_or_le _ _ _).trans (add_le_add (pr_found_le m depth.1 v) (ih depth.2))
  refine (Law.ex_mono coins fun c => (Law.pr_mono _ (found c)).trans (union _ (depth c))).trans ?_
  grw [Law.ex_mul_const, Law.ex_div_const, size]

/-- Theorem 7.2 with the bound on the norm. -/
theorem IsMergeTreeDecoder.success_le {Coins : Type} {coins : Law Coins} {A : Decoder Coins} {d : ℕ} {g : ℝ}
    (h : IsMergeTreeDecoder coins A d (2 ^ g)) {v : ℕ} (w : ℕ) (c : ℝ) (hv : v ≤ w) (hw : w ≤ 384 := by norm_num)
    (hd : 1 ≤ d := by norm_num) (small : excess w (1 + 1 / d) ≤ 2 * c := by numerical) :
    (decoding coins).success A v ≤ c * 2 ^ (g - v) := by
  refine Law.ex_le_const (unif _) fun X => (merge_tree_bound _ _ _ _ _ _ _ (h X v (t_eq ▸ hv.trans hw))).trans ?_
  calc _ ≤ 2 ^ g / 2 * (2 * c / 2 ^ v) := by grw [norm_firstEntries_le hv hw hd, small]
    _ = c * 2 ^ (g - v) := by rw [Real.rpow_sub two_pos, Real.rpow_natCast]; ring

theorem merge_trees_are_within_baseline : MergeTreesAreWithinBaseline := fun Coins coins A g => by
  have full (a b : ℕ) (sum : a + b = 384) : (2 : ℝ) ^ a * 2 ^ (g - t) = 2 ^ g / 2 ^ b := by
    rw [t_eq, ← sum, Real.rpow_sub two_pos, Real.rpow_natCast, pow_add]
    field_simp
  refine ⟨fun h => ⟨?_, fun v hv => ?_⟩, fun h => ⟨?_, fun v hv => ?_⟩⟩
  · exact (h.success_le 384 (2 ^ 0) t_eq.le).trans_eq (full 0 384 rfl)
  · exact (h.success_le 384 1 (t_eq ▸ hv)).trans_eq (one_mul _)
  · exact (h.success_le 384 (2 ^ 2) t_eq.le).trans_eq (full 2 382 rfl)
  · exact (h.success_le 170 1 hv).trans_eq (one_mul _)

/-- The tests use at most 122 errors. -/
theorem quiet_on_merge_trees : QuietOnMergeTrees := fun Coins coins _ g _ mem A merges =>
  quiet_of_mem_tableOfLevels mem fun v hv => ((merge_trees_are_within_baseline Coins coins A g).2 merges).2 v (by omega)

end EarlyWarning
