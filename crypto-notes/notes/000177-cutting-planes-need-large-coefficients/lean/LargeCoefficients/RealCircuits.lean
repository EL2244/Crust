import LargeCoefficients.RealCircuits.Basic
import LargeCoefficients.Adversary
import LargeCoefficients.Game.Formula
/-!
# Circuits for the winner of the game (Proposition 5.6)

Backward induction is a small real circuit. In the other direction a monotone real circuit is a triangle-dag, in which a
wire gives the pairs where it is larger on the row than on the column.
-/
noncomputable section
namespace LargeCoefficients.Game
open ProofSystems Complexity
variable {G : Game} {wires : List (Wire G.InputBit)}

/-- The upper bound of Proposition 5.6. -/
theorem exists_minMaxPlusCircuit (G : Game) [NeZero G.n] [NeZero G.L] :
    ∃ wires, MinMaxPlusCircuit G.win wires ∧ wires.length ≤ 6 * G.m := by
  obtain ⟨wires, valid, out, length⟩ := G.circuit.exists_wires (G.k + 1)
  refine ⟨wires, ⟨valid, _, out, G.T, fun x => (win_iff_le_value x).trans Nat.cast_le.symm⟩, length.trans ?_⟩
  have := G.card_gate_le
  have := Nat.zero_le (Fintype.card G.Weight * G.k)
  rw [m_eq]; linarith

/-- The node of a wire. -/
def nodeOfWire (g : Wire G.InputBit) : G.Node :=
  ⟨fun x => g (G.bits (G.rowWeights x)), fun y => g (G.bits (G.columnWeights y))⟩

theorem triangleDag_of_circuit (h : MonotoneRealCircuit G.win wires) : G.TriangleDag (wires.map nodeOfWire) := by
  refine ⟨h.1.map nodeOfWire fun args _ gate => ⟨_, ?_, List.Subset.refl _⟩, _, List.mem_map_of_mem h.2,
    fun x y => by simp [Node.Contains, nodeOfWire, win_row, win_column]⟩
  cases gate with
  | input bit =>
    refine .leaf bit fun x y => ?_
    simp only [Node.Contains, nodeOfWire]
    split_ifs <;> simp_all
  | apply f g mono =>
    -- If a nondecreasing gate is larger on the row than on the column, then so is one of its arguments.
    refine .union fun x y larger => ?_
    by_contra neither
    exact (mono (Prod.mk_le_mk.2 ((not_or.1 neither).imp not_lt.1 not_lt.1))).not_gt larger

/-- The lower bound of Proposition 5.6, for any admissible game. -/
theorem large_circuit (adm : G.Admissible) (h : MonotoneRealCircuit G.win wires)
    (few : ∀ g ∈ wires, (Set.range g).ncard ≤ G.R) : 2 ^ (G.w - 3) < wires.length := by
  by_contra! small
  obtain ⟨_, mem, many⟩ := many_values G adm _ (triangleDag_of_circuit h) (by simpa using small)
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 mem
  refine many.not_ge (le_trans (Nat.cast_le.2 ?_) (few g hg))
  exact Set.ncard_le_ncard (Set.range_comp_subset_range _ g) (Set.finite_range g)

theorem large_boolean_circuit [NeZero G.L] (adm : G.Admissible) (two : 2 ≤ G.R) {s : ℕ} (h : InSize .monotone G.win s) :
    2 ^ (G.w - 3) < G.m + 2 + s := by
  have : Nonempty G.InputBit := ⟨(.start 0, 0)⟩
  obtain ⟨wires, circuit, values, length⟩ := exists_wires_of_inSize h
  rw [m, Nat.card_eq_fintype_card]
  exact (large_circuit adm circuit fun g hg => le_trans (by exact_mod_cast values g hg) two).trans_le length

end LargeCoefficients.Game
