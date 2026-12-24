import ThresholdCircuits.Networks.Basic
import ThresholdCircuits.Reductions.Loads
import ThresholdCircuits.Expansions.Defs

/-!
# Gadgets that uncross two wires

This is all that the rest of the proof needs from a counterexample to the theorem on crossings. The points 0, 1, 2, 3
are the corners of a unit square, in cyclic order, and we measure wires by taxicab distance. Two crossing wires of `q`
bits have length `4 q`, and uncrossed wires have length `2 q`.
-/

noncomputable section

namespace ThresholdCircuits

/-- Wires of `q` bits from corner 0 to corner 2, and from corner 1 to corner 3. -/
def diagonals (q : ℕ) (x : Fin 4 × Fin q → Bool) : ℤ := if ∀ i, x (0, i) = x (2, i) ∧ x (1, i) = x (3, i) then 1 else 0

/-- The taxicab distance between two corners. -/
def taxicab (u v : Fin 4) : ℝ := if u = v then 0 else if u = v + 2 then 2 else 1

theorem len_taxicab_le (y : Load (Fin 4)) : len taxicab y ≤ y.card * 2 :=
  (len_le_len (ρ' := fun _ _ => 2) fun e _ => by unfold taxicab; split_ifs <;> norm_num).trans (len_const ..).le

/-- For some width `q`, the two diagonals expand in one round into few networks. Each of them is nearly as short as two
sides, or else it has a weight of `K q`, where `K` is as large as we like. -/
def UncrossingGadgetsExist : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℕ, ∀ K : ℕ, ∃ q ρ : ℕ, 1 ≤ ρ ∧ ρ ≤ η * q ∧ C * q ≤ 2 ^ ρ ∧
    ExpandsInto 1 (diagonals q) 1 (2 ^ ρ) fun κ G => κ.Bounded (2 ^ ρ) ∧ -(C * q : ℤ) ≤ κ 0 .weight ∧
      ∃ y c, Net Finset.univ Prod.fst y c G ∧ y.card ≤ C * q ∧ (len taxicab y ≤ (2 + η) * q ∨ K * q ≤ κ 0 .weight)

end ThresholdCircuits
