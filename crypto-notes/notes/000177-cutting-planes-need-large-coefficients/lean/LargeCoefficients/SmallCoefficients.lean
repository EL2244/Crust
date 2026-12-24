import LargeCoefficients.Adversary
import LargeCoefficients.Game.Formula
import LargeCoefficients.Formula.Solutions
import Shared.ProofSystems.CuttingPlanes.Basic
/-!
# A refutation is a triangle-dag (Proposition 5.2)

Fill in the first half of the formula from a row and the second from a column. A line is then false when a sum over the
first half exceeds a sum over the second, and with small coefficients the first sum takes few values.
-/
noncomputable section
namespace LargeCoefficients.Game
open ProofSystems CuttingPlanes Finset NumberCircuit
variable {G : Game} [NeZero G.n] [NeZero G.L]

/-- The assignment whose first half evaluates the row and whose second half evaluates the column. -/
def assignment (x : G.Row) (y : G.Column) : G.Variable → Bool :=
  G.circuit.run G.K G.T fun half => G.numbers (G.bits (if half then G.columnWeights y else G.rowWeights x))

/-- The sum of the terms of a line that belong to one half of the formula. -/
def halfSum (I : Inequality G.Variable) (half : Bool) (x : G.Row) (y : G.Column) : ℤ :=
  ∑ v, I.coeff (half, v) * (assignment x y (half, v)).toInt

/-- The node of a line. The first half does not depend on the column, nor the second on the row. -/
def nodeOf (I : Inequality G.Variable) : G.Node where
  a x := (-halfSum I false x default : ℤ)
  b y := (halfSum I true default y - I.bound : ℤ)

theorem nodeOf_contains {I : Inequality G.Variable} {x y} : (nodeOf I).Contains x y ↔ ¬I.Holds (assignment x y) := by
  have split : ∑ v, I.coeff v * (assignment x y v).toInt = halfSum I true default y + halfSum I false x default := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]; rfl
  simp only [Node.Contains, nodeOf, Int.cast_lt, Inequality.Holds, split]
  omega

/-- An axiom is a leaf. -/
theorem leaf_of_axiom {I : Inequality G.Variable} (h : Axiom G.formula I) : G.DagStep [] (nodeOf I) := by
  have any : G.InputBit := (.start 0, 0)
  have : Nonempty G.InputBit := ⟨any⟩
  cases h with
  | clause mem =>
    obtain ⟨bit, blame⟩ := exists_bit_of_clause mem
    refine .leaf bit fun x y inside => ?_
    have := blame (fun half => G.numbers (G.bits (if half then G.columnWeights y else G.rowWeights x)))
      (fun _ _ => Nat.ofBits_lt_two_pow _) (fun _ => value_lt _) ((win_iff_le_value _).1 (win_row x))
      (not_le.1 (mt (win_iff_le_value _).2 (by simp [win_column]))) (mt holds_ofClause.2 (nodeOf_contains.1 inside))
    simpa [numbers] using this
  | nonneg v | le_one v =>
    refine .leaf any fun x y inside => (nodeOf_contains.1 inside ?_).elim
    cases h : assignment x y v <;> simp [Inequality.Holds, h]

theorem triangleDag_of_refutation {lines} (h : SemanticRefutation G.formula lines) : G.TriangleDag (lines.map nodeOf) := by
  refine ⟨h.1.map nodeOf fun premises line rule => ?_, _, List.mem_map_of_mem h.2, fun x y => ?_⟩
  · cases rule with
    | given h => exact ⟨[], leaf_of_axiom h, by simp⟩
    | @implied I J _ implies =>
      refine ⟨[nodeOf I, nodeOf J], .union fun x y => ?_, by simp⟩
      simp only [nodeOf_contains, ← not_and_or]
      exact mt (And.elim (implies _))
  · simp [nodeOf_contains, Inequality.Holds, contradiction]

/-- The one fact about small coefficients that is used. -/
theorem few_values {I : Inequality G.Variable} {B : ℕ} (small : ∀ v, |I.coeff v| ≤ B) :
    (Set.range (nodeOf I).a).ncard ≤ Fintype.card G.Variable * B + 1 := by
  rw [Fintype.card_prod, Fintype.card_bool, mul_assoc]
  generalize eq : Fintype.card (Option (G.Weight ⊕ G.Gate) × Register × Fin (G.K + 1)) * B = radius
  have bounded (x) : |-halfSum I false x default| ≤ radius := by
    rw [abs_neg, ← eq]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (B : ℤ)) fun v _ => ?_).trans ?_)
    · cases assignment x default (false, v) <;> simp [small]
    · rw [sum_const, nsmul_eq_mul, Nat.cast_mul, card_univ]
  calc _ ≤ (((Icc (-radius : ℤ) radius).image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ).ncard :=
        Set.ncard_le_ncard (Set.range_subset_iff.2 fun x => mem_image_of_mem _ (mem_Icc.2 (abs_le.1 (bounded x))))
    _ ≤ _ := by
      rw [Set.ncard_coe_finset]
      exact card_image_le.trans (by rw [Int.card_Icc]; omega)

/-- **Proposition 5.2,** for any admissible game. -/
theorem long_refutation (adm : G.Admissible) {B : ℕ} (hB : (Fintype.card G.Variable * B + 1 : ℕ) ≤ G.R) {lines}
    (h : SemanticRefutation G.formula lines) (small : ∀ I ∈ lines, ∀ v, |I.coeff v| ≤ B) : 2 ^ (G.w - 3) < lines.length := by
  by_contra! short
  obtain ⟨g, mem, many⟩ := many_values G adm _ (triangleDag_of_refutation h) (by simpa using short)
  obtain ⟨I, hI, rfl⟩ := List.mem_map.1 mem
  exact many.not_ge ((Nat.cast_le.2 (few_values (small I hI))).trans hB)

end LargeCoefficients.Game
