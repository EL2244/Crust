import CircularFlows.OddCuts
import CircularFlows.SimpleGraphs
import CircularFlows.Counterexamples.Cliques
import CircularFlows.Counterexamples.Gadget

/-! # The bound 4k + 2 is optimal

The paper cites the counterexamples of Han, Li, Wu and Zhang to Jaeger's conjecture. Here such graphs are built and checked,
so that nothing is assumed. One construction, modeled on theirs, gives both edge-connectivity 4k for k ≥ 3 and
4k + 1 for k ≥ 5.

1. `Counterexamples/Gadget`: a complete graph on 4k vertices, with some triangles and with paths between two terminals,
   cannot carry a certain current from one terminal to the other.
2. `Counterexamples/Wheel`: on the rim of a wheel with an odd number of spokes, every current occurs.
3. `Counterexamples/Cliques`: the triangles double some edges, and replacing each vertex by a large complete graph gives a
   simple graph with the same properties. -/

namespace CircularFlows
open CircularFlows Counterexample

/-- **The counterexamples.** For `i = 0, 1` and `k ≥ 3 + 2 i`, some loopless (4k + i)-edge-connected graph has no modulo
(2k + 1)-orientation. -/
theorem not_forcesOrientation {k i : ℕ} (small : i ≤ 1) (large : 3 + 2 * i ≤ k) :
    ¬ForcesOrientation (4 * k + i) (2 * k + 1) := by
  -- This is where `k` has to be large: k - 1 - i triangles and 2k + i paths must reach all 4k vertices.
  obtain ⟨corner, port, layout⟩ :=
    exists_layout (n := 4 * k) (q := k - 1 - i) (d := 2 * k + i) (by omega) (by omega) (by omega)
  have loopless : (wheel (4 * k + 1) (gadget corner port)).IsLoopless := wheel_isLoopless (by omega) layout.isLoopless
  have connected : (wheel (4 * k + 1) (gadget corner port)).IsEdgeConnected (min (4 * k + 1) (2 * (2 * k + i))) :=
    wheel_isEdgeConnected (by omega) (by omega) (le_card_cut_of_separates corner port)
      (layout.le_card_cut (by omega) (by omega))
  have no_orientation : ¬(wheel (4 * k + 1) (gadget corner port)).HasModuloOrientation (2 * k + 1) :=
    wheel_not_hasModuloOrientation ⟨2 * k, by omega⟩ (by omega) (gadget_cannotCarry corner port (by omega) le_rfl)
  exact fun forces => no_orientation (forces _ _ _ loopless (connected.mono (by omega)))

/-- Jaeger's circular flow conjecture is false for `k ≥ 3`. -/
theorem jaeger_conjecture_fails : JaegerConjectureFails := fun _ three => not_forcesOrientation zero_le_one three

/-- **For `k ≥ 5`, the least edge-connectivity that forces a modulo (2k + 1)-orientation is 4k + 2.** -/
theorem least_connectivity : LeastConnectivity := by
  refine fun k five => ⟨fun V E _ _ G _ connected => ?_, fun l forces => ?_⟩
  · obtain ⟨D, orients, balanced, -⟩ := modulo_orientations V E G k connected
    exact ⟨D, orients, balanced⟩
  · by_contra! less
    exact not_forcesOrientation le_rfl five fun V E _ _ G loopless connected =>
      forces V E G loopless (connected.mono (by omega))

/-- Parallel edges make no difference. -/
theorem simple_graphs_suffice : SimpleGraphsSuffice := by
  classical
  refine fun l m => ⟨fun forces V _ G connected => ?_,
    fun forces => forcesOrientation_of_simple fun V E _ _ G simple connected => ?_⟩
  · obtain ⟨H, simple, same⟩ := exists_toSimpleGraph_eq G
    obtain ⟨D, orients, balanced⟩ := forces V _ H simple.1 ((Multigraph.isEdgeConnected_iff simple.2).2 (by rwa [same]))
    obtain ⟨edges, rest⟩ := orients.digraph simple balanced
    exact ⟨_, edges.trans same, rest⟩
  · obtain ⟨D, same, oneWay, balanced⟩ := forces V _ ((Multigraph.isEdgeConnected_iff simple.2).1 connected)
    exact Multigraph.hasModuloOrientation_of_digraph simple same oneWay balanced

/-- **So the answer 4k + 2 holds for simple graphs.** -/
theorem least_connectivity_of_simple_graphs : LeastConnectivityOfSimpleGraphs := fun k five => by
  simpa only [simple_graphs_suffice _] using least_connectivity k five

/-- For `k ≥ 3`, the least odd-edge-connectivity that forces a modulo (2k + 1)-orientation is 4k + 3. -/
theorem least_odd_connectivity : LeastOddConnectivity := by
  refine fun k three => ⟨⟨⟨2 * k + 1, by omega⟩, fun V E _ _ G _ connected => ?_⟩, fun l ⟨⟨j, odd⟩, forces⟩ => ?_⟩
  · -- Theorem 1.4 gives φ_c < 2 + 4 / (4k + 1) ≤ 2 + 1 / k.
    refine (orientation_iff_circular V E G k (by omega)).2
      ((flows_from_odd_cuts V E G _ (by omega) ⟨2 * k + 1, by omega⟩ connected).hasCircularFlow ?_)
    have : (3 : ℝ) ≤ k := by exact_mod_cast three
    push_cast
    rw [add_le_add_iff_left, div_le_div_iff₀] <;> linarith
  · -- The 4k-edge-connected counterexamples are odd-(4k + 1)-edge-connected.
    by_contra! less
    exact jaeger_conjecture_fails k three fun V E _ _ G loopless connected =>
      forces V E G loopless ((connected.isOddEdgeConnected_succ ⟨2 * k, by omega⟩).mono (by omega))

end CircularFlows
