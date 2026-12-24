import CircularFlows.OddCuts

/-! # The circular flow number exists exactly for bridgeless graphs -/

namespace CircularFlows
open CircularFlows Finset

namespace Multigraph
variable {V E : Type} [Fintype E] {G : Multigraph V E} {r : ℝ}

/-- A flow carries nothing on a bridge. -/
theorem HasCircularFlow.isBridgeless (h : G.HasCircularFlow r) : G.IsBridgeless := by
  classical
  intro S one
  obtain ⟨-, f, flow, bounds⟩ := h
  obtain ⟨a, bridge⟩ := card_eq_one.1 one
  have across (e) : (G.tail e ∈ S ↔ G.head e ∉ S) ↔ e = a := by rw [← G.mem_cut, bridge, mem_singleton]
  have total := G.sum_boundary f S
  rw [sum_eq_zero fun v _ => flow v, Fintype.sum_eq_single a fun e ne => by
    simp [show G.tail e ∈ S ↔ G.head e ∈ S by have := across e; clear * - this ne; tauto]] at total
  have zero : f a = 0 := by by_cases h : G.head a ∈ S <;> simpa [(across a).2 rfl, h] using total.symm
  exact absurd (bounds a).1 (by simp [zero])

/-- By compactness, there is a least `r`. -/
theorem HasCircularFlow.exists_flowNumber (h : G.HasCircularFlow r) : ∃ φ, G.HasFlowNumber φ := by
  let flows : Set (ℝ × (E → ℝ)) :=
    (⋂ v, {p | G.boundary p.2 v = 0}) ∩ ⋂ e, {p | 1 ≤ |p.2 e|} ∩ {p | |p.2 e| ≤ p.1 - 1}
  have closed : IsClosed flows :=
    (isClosed_iInter fun v => isClosed_eq (by unfold boundary; fun_prop) continuous_const).inter
      (isClosed_iInter fun e => (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  let K := Set.Icc 2 r ×ˢ Set.Icc (fun _ : E => -r) (fun _ => r) ∩ flows
  have mem {x : ℝ} (le : x ≤ r) : G.HasCircularFlow x → ∃ f, (x, f) ∈ K := fun ⟨two, f, flow, bounds⟩ =>
    have within (e) := abs_le.1 ((bounds e).2.trans (by linarith : x - 1 ≤ r))
    ⟨f, ⟨⟨two, le⟩, fun e => (within e).1, fun e => (within e).2⟩, Set.mem_iInter.2 flow, Set.mem_iInter.2 bounds⟩
  have compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right closed
  obtain ⟨⟨φ, f⟩, ⟨⟨⟨two, le⟩, -⟩, flow, bounds⟩, least⟩ :=
    compact.exists_isMinOn ⟨_, (mem le_rfl h).choose_spec⟩ continuous_fst.continuousOn
  refine ⟨φ, ⟨two, f, fun v => Set.mem_iInter.1 flow v, fun e => Set.mem_iInter.1 bounds e⟩, fun x hx => ?_⟩
  obtain small | large := le_total x r
  exacts [least (mem small hx).choose_spec, le.trans large]

end Multigraph

theorem flow_number_exists : FlowNumberExists := by
  intro V E _ _ G
  refine ⟨⟨fun bridgeless => ?_, fun ⟨_, h⟩ => Multigraph.HasCircularFlow.isBridgeless h.1⟩, fun φ r h => ?_⟩
  · exact ((nowhere_zero_iff_circular V E G 6 (by decide)).1 (six_flow_theorem V E G bridgeless)).exists_flowNumber
  · exact ⟨⟨fun flow => h.2 flow, Multigraph.HasCircularFlow.mono h.1⟩,
      fun ⟨_, lt, flow⟩ => (h.2 flow).trans_lt lt, fun lt => ⟨φ, lt, h.1⟩⟩

end CircularFlows
