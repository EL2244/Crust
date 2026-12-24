import CircularFlows.Rounding
import CircularFlows.TreePacking
import CircularFlows.Sharpness.Petersen
import CircularFlows.Sharpness.Complete
import CircularFlows.Sharpness.Bipartite
import CircularFlows.Sharpness.StrongConnectivity

/-! # Which bounds are sharp

The first three paragraphs of Section 6. The strength of each example is |E| / (|V| - 1) (`Sharpness/EdgeTransitive`). Its
circular flow comes from Theorem 1.3. That there is no better flow, which the paper cites, is proved by comparing the
edges that leave a suitable set with those that enter it (`Sharpness/Valuations`). -/

namespace CircularFlows
open CircularFlows

/-- **The Petersen graph attains the bound of Theorem 1.3.** -/
theorem petersen_is_sharp : PetersenIsSharp := by
  have flow := (flows_from_strength _ _ petersenGraph).2
  rw [Petersen.strength_eq] at flow
  exact ⟨Petersen.strength_eq, (flow (by norm_num)).mono (by norm_num), fun _ => Petersen.five_le_of_hasCircularFlow⟩

/-- **So do the complete graphs of even order.** -/
theorem complete_graphs_are_sharp : CompleteGraphsAreSharp := by
  intro m two
  have : Nontrivial (Fin (2 * m)) := Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_fin]; omega)
  have strength : (completeGraph (2 * m)).strength = m := by rw [Complete.strength_eq (by omega)]; simp
  have flow := (flows_from_strength _ _ (completeGraph (2 * m))).2
  rw [strength] at flow
  refine ⟨strength, ⟨flow (by exact_mod_cast two), fun _ => Complete.le_of_hasCircularFlow two⟩, Complete.isEdgeConnected,
    fun l connected => ?_⟩
  simpa [Complete.card_cut] using connected {⟨0, by omega⟩} _ (Finset.mem_singleton_self _) ⟨1, by omega⟩ (by simp [Fin.ext_iff])

/-- **Edge-connectivity 6 forces φ_c < 3, and 5 does not,** since the complete graph on six vertices has φ_c = 3. -/
theorem least_connectivity_below_three : LeastConnectivityBelowThree := by
  refine ⟨fun V E _ _ G _ connected => ?_, fun l forces => not_lt.1 fun small => ?_⟩
  · obtain ⟨r, lt, flow⟩ := flows_from_connectivity V E G 6 (by omega) connected
    exact ⟨r, lt.trans_eq (by norm_num), flow⟩
  · obtain ⟨-, ⟨-, least⟩, connected, -⟩ := complete_graphs_are_sharp 3 (by omega)
    obtain ⟨r, lt, flow⟩ := forces _ _ (completeGraph (2 * 3)) Complete.isSimple.1 (connected.mono (by omega))
    exact absurd ((least flow).trans_lt lt) (by norm_num)

/-- **Theorem 1.1 needs all `m` trees.** The examples are complete bipartite graphs with one part of size `m`. -/
theorem fewer_trees_fail : FewerTreesFail := by
  intro m three ε pos
  have one : 1 ≤ m := by omega
  obtain ⟨N, hN, strong⟩ := CompleteBipartite.exists_le_strength one (lt_min pos one_pos)
  have nontrivial := CompleteBipartite.nontrivial one hN
  have trees : (completeBipartite m N).HasDisjointSpanningTrees (m - 1) :=
    (tree_packing _ _ _ _).2 (by rw [Nat.cast_sub one, Nat.cast_one]; linarith [min_le_right ε 1])
  exact ⟨_, _, inferInstance, inferInstance, nontrivial, completeBipartite m N, CompleteBipartite.isSimple, trees,
    by linarith [min_le_left ε 1], CompleteBipartite.exists_impossible_outDegrees three⟩

/-- **Strongly connected orientations attain all out-degrees modulo `m` if and only if τ > m.** -/
theorem strongly_connected_out_degrees : StronglyConnectedOutDegrees := fun _ _ _ _ _ G _ one =>
  ⟨G.exists_stronglyConnected one, Multigraph.lt_strength_of_stronglyConnected⟩

end CircularFlows
