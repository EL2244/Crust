import OptimalRounds.Sparse.ThreeRounds.Forgetting
import OptimalRounds.Sparse.ThreeRounds.KeyGroups

/-!
# Decomposition of three rounds

Cover the block with overlapping patches of constant size (`Patches`). The keys of three rounds generate all even
permutations of a patch (`KeyGroups`). A patch is a finite object, so these keys shrink what is not mixed on it by a
constant factor (`LocalGap`), and the factors multiply across disjoint patches (`Truncation`, `Layers`). What remains is
mixed on almost every patch. Mixing one patch hardly disturbs the others, since the overlaps are large (`Overlap`,
`Merging`, `Faults`). And the patches overlap along an expander, so almost all of them merge into one giant set
(`GiantSet`).

`Decomposition` puts these steps together. The names are those of the files in the folder `ThreeRounds`.
-/

noncomputable section
namespace OptimalRounds.Sparse
open AESIndependence

/-- **Lemma 12.7.** In either direction, three rounds leave only functions that forget all but `m / D` words. The
lengths of these functions add up to `w ^ m`, for `w` as close to 1 as we like, and the remainder is exponentially
small. -/
theorem three_rounds {a b D : ℕ} (ha : 4 ≤ a) (hb : 3 ≤ b) (hD : 0 < D) (Γ κ : ℕ) {w : ℝ} (hw : 1 < w) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ᶠ m in Filter.atTop, ∀ σ : Design m a b,
      σ.graph.LocalSparsity Γ → σ.graph.EdgeExpansion (a ^ 3 * D) κ → ∀ t ≤ 2 ^ m,
        BothWays σ.round fun R => ThreeRoundsLeaveSlow R t (m / D) (w ^ m) (τ ^ m) := by
  have a_pos : 0 < a := by omega
  obtain ⟨τ, τ_pos, τ_lt, large⟩ := four_layers_decompose (D := D * a * a) ha hb (by positivity) Γ κ hw
  refine ⟨τ, τ_pos, τ_lt, ?_⟩
  filter_upwards [large, Filter.eventually_gt_atTop 0] with m decompose m_pos σ sparse expands t ht
  rw [show a ^ 3 * D = D * a * a * a by ring] at expands
  obtain ⟨forward, backward⟩ := σ.four_layers (by omega) hb
  have slow (v : TupleSpace (State (Fin m × Fin a) b) t) (mixed : MostlyMixed (tuples _ t) m D v) : Slow (m / D) v :=
    mixed.slow (by omega) hD ht (by rw [σ.graph.card_pos]; nlinarith)
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have terms := decompose _ _ sparse expands _ forward _ (tuples _ t) (tuples _ t σ.round f)
    rw [OrthRep.norm_map] at terms
    rw [σ.three_rounds_forward]
    exact ((terms.round σ.columnwise).round σ.columnwise).imp_good slow
  · have terms := decompose _ _ sparse.reverse expands.reverse _ backward _ (tuples _ t)
      (tuples _ t σ.round⁻¹ (tuples _ t σ.round⁻¹ f))
    rw [OrthRep.norm_map, OrthRep.norm_map] at terms
    rw [σ.three_rounds_backward]
    exact (terms.round σ.columnwise.inv).imp_good fun v ⟨K, few, mixed⟩ =>
      slow v ⟨K, (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right D a_pos)).trans few, mixed⟩

end OptimalRounds.Sparse
