import MonotoneMatching.Circuits.Basic

/-!
# A rectangle-dag is a monotone circuit

If two rectangles cover a third, they split either its rows or its columns. In the first case the node is an OR gate, and in
the second an AND gate. The leaves are the variables.
-/

namespace MonotoneMatching.RectangleDag

open Finset

variable {U W O : Type} {Solves : U → W → O → Prop} (D : RectangleDag Solves)

/-- Every row of the node lies in a child that has all its columns. -/
def SplitsRows (g : Fin D.size) : Prop := ∀ x ∈ D.rows g, ∃ g' ∈ D.children g, x ∈ D.rows g' ∧ D.columns g ⊆ D.columns g'

/-- A node that does not split its rows splits its columns. -/
theorem splitsColumns {g : Fin D.size} (inner : D.children g ≠ ∅) (h : ¬D.SplitsRows g) {y : W} (hy : y ∈ D.columns g) :
    ∃ g' ∈ D.children g, y ∈ D.columns g' ∧ D.rows g ⊆ D.rows g' := by
  -- Some row `x` meets both children, and each of them misses a column.
  simp only [SplitsRows, not_forall, not_exists, not_and, Set.not_subset] at h
  obtain ⟨x, hx, misses⟩ := h
  obtain ⟨g₁, child₁, x₁, y₁⟩ := D.covered g inner x hx y hy
  obtain ⟨y', hy', outside₁⟩ := misses g₁ child₁ x₁
  obtain ⟨g₂, child₂, x₂, y₂⟩ := D.covered g inner x hx y' hy'
  obtain ⟨y'', hy'', outside₂⟩ := misses g₂ child₂ x₂
  have both : {g₁, g₂} = D.children g := eq_of_subset_of_card_le (by simp [insert_subset_iff, child₁, child₂])
    ((D.outdegree g).trans (card_pair fun h : g₁ = g₂ => outside₁ (h ▸ y₂)).ge)
  -- The column that the second child misses lies wholly in the first.
  refine ⟨g₁, child₁, y₁, fun x' hx' => ?_⟩
  obtain ⟨g₃, child₃, x₃, y₃⟩ := D.covered g inner x' hx' y'' hy''
  obtain rfl | rfl : g₃ = g₁ ∨ g₃ = g₂ := by simpa [← both] using child₃
  exacts [x₃, (outside₂ y₃).elim]

open Classical in
/-- The circuit of a rectangle-dag. -/
@[reducible] noncomputable def circuit : MonotoneCircuit {g // D.children g = ∅} where
  size := D.size
  gate g :=
    if leaf : D.children g = ∅ then .input ⟨g, leaf⟩
    else if D.SplitsRows g then .or {g' | g' ∈ D.children g ∧ D.columns g ⊆ D.columns g'}
    else .and {g' | g' ∈ D.children g ∧ D.rows g ⊆ D.rows g'}
  acyclic g g' h := D.acyclic g g' (by split_ifs at h; exacts [h.elim, h.1, h.1])
  output := D.root.choose

/-- Every gate accepts its rows and rejects its columns. -/
theorem circuit_fires (g : Fin D.size) :
    (∀ x ∈ D.rows g, D.circuit.Fires {l | x ∈ D.rows l} g) ∧ ∀ y ∈ D.columns g, ¬D.circuit.Fires {l | y ∉ D.columns l} g := by
  have ih (g') (_ : g' ∈ D.children g) := circuit_fires g'
  by_cases leaf : D.children g = ∅
  · have gate : D.circuit.gate g = .input ⟨g, leaf⟩ := dite_eq_left leaf
    exact ⟨fun x hx => .input gate hx, fun y hy fires => (MonotoneCircuit.fires_input gate).1 fires hy⟩
  by_cases rows : D.SplitsRows g
  · have gate : D.circuit.gate g = .or _ := (dite_eq_right leaf).trans (ite_eq_left rows)
    refine ⟨fun x hx => ?_, fun y hy fires => ?_⟩
    · obtain ⟨g', child, mem, all⟩ := rows x hx
      exact .or gate ⟨child, all⟩ ((ih g' child).1 x mem)
    · obtain ⟨g', ⟨child, all⟩, fires'⟩ := (MonotoneCircuit.fires_or gate).1 fires
      exact (ih g' child).2 y (all hy) fires'
  · have gate : D.circuit.gate g = .and _ := (dite_eq_right leaf).trans (ite_eq_right rows)
    refine ⟨fun x hx => .and gate fun g' ⟨child, all⟩ => (ih g' child).1 x (all hx), fun y hy fires => ?_⟩
    obtain ⟨g', child, mem, all⟩ := D.splitsColumns leaf rows hy
    exact (ih g' child).2 y mem ((MonotoneCircuit.fires_and gate).1 fires g' ⟨child, all⟩)
termination_by g.val
decreasing_by exact D.acyclic g g' ‹_›

theorem circuit_accepts (x : U) : D.circuit.Accepts {l | x ∈ D.rows l} :=
  (D.circuit_fires _).1 x (Set.eq_univ_iff_forall.1 D.root.choose_spec.1 x)

theorem circuit_rejects (y : W) : ¬D.circuit.Accepts {l | y ∉ D.columns l} :=
  (D.circuit_fires _).2 y (Set.eq_univ_iff_forall.1 D.root.choose_spec.2 y)

end MonotoneMatching.RectangleDag
