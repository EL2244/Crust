import AaronsonAmbainis.Statements.Sharpness
import Shared.Algebra.MvPolynomial.Functions
import Shared.Complexity.Boolean.DecisionTree

/-!
# A quadratic gap between rational degree and queries

The function is that of display (9.1): does every row of an `m × m` grid contain a one? It accepts an odd number of inputs,
and for that reason a decision tree for it must sometimes read the whole grid.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Function Complexity

namespace Grid

/-! ## An odd number of accepted inputs -/

section
variable {ι : Type} {D : ℕ} {f : (ι → Bool) → ZMod 2}

theorem degree_of_decisionTree (tree : HasDecisionTree f D) : HasCubeDegreeLE f D :=
  tree.induction (P := fun D f => HasCubeDegreeLE f D) (fun _ => .const) fun _ i _ branches =>
    (HasDegreeLEIn.sum (I := univ) fun (b : Bool) _ =>
      (branches b).mul (hasCubeDegreeLE_comp_apply (fun v => if v = b then 1 else 0) i)).congr fun x => by
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

/-- Over the field with two elements, a polynomial of less than full degree has the value one an even number of times. -/
theorem sum_eq_zero_of_degree [Fintype ι] [DecidableEq ι] (degree : HasCubeDegreeLE f D) (low : D < Fintype.card ι) :
    ∑ x, f x = 0 := by
  obtain ⟨p, small, value⟩ := degree
  have bits : Bijective fun b : Bool => if b then (1 : ZMod 2) else 0 := by decide
  exact (Fintype.sum_bijective _ bits.comp_left _ _ value).trans (p.sum_eval_eq_zero (by simpa using small.trans_lt low))

end

/-! ## The grid -/

variable {m : ℕ}

/-- A string of `m²` bits, arranged in `m` rows. -/
def rows : (Fin (m * m) → Bool) ≃ (Fin m → Fin m → Bool) :=
  (finProdFinEquiv.symm.arrowCongr (.refl Bool)).trans (Equiv.curry _ _ _)

/-- Every row contains a one. -/
def everyRow (x : Fin (m * m) → Bool) : Bool := ∀ u, rows x u ≠ fun _ => false

/-- The polynomial `a` counts the ways to choose a one in every row. -/
def choices (x : Fin (m * m) → Bool) : ℝ := ∏ u, ∑ v, if rows x u v then 1 else 0

/-- The polynomial `b` counts the rows without a one. -/
def emptyRows (x : Fin (m * m) → Bool) : ℝ := ∑ u, ∏ v, if rows x u v = false then 1 else 0

theorem degree_choices : HasCubeDegreeLE (choices (m := m)) m :=
  (HasDegreeLEIn.prod (d := fun _ => 1) fun _ _ => .sum fun _ _ => hasCubeDegreeLE_bit _).mono (by simp)

theorem degree_emptyRows : HasCubeDegreeLE (emptyRows (m := m)) m :=
  .sum fun _ _ => (HasDegreeLEIn.prod (d := fun _ => 1) fun _ _ =>
    hasCubeDegreeLE_comp_apply (fun b => if b = false then (1 : ℝ) else 0) _).mono (by simp)

theorem choices_eq_zero_iff (x : Fin (m * m) → Bool) : choices x = 0 ↔ everyRow x = false := by
  simp [choices, everyRow, prod_eq_zero_iff, funext_iff]

theorem emptyRows_eq_zero_iff (x : Fin (m * m) → Bool) : emptyRows x = 0 ↔ everyRow x = true := by
  simp [emptyRows, everyRow, prod_boole, funext_iff]

/-- The number of accepted inputs is `(2ᵐ - 1)ᵐ`, which is odd. -/
theorem sum_everyRow : ∑ x : Fin (m * m) → Bool, (if everyRow x then 1 else 0 : ZMod 2) = 1 :=
  calc ∑ x : Fin (m * m) → Bool, (if everyRow x then 1 else 0 : ZMod 2)
      = ∑ g : Fin m → Fin m → Bool, ∏ u, if g u ≠ fun _ => false then 1 else 0 :=
        Fintype.sum_equiv rows _ _ fun x => by rw [prod_boole]; simp [everyRow]
    _ = ∏ _u : Fin m, ∑ row : Fin m → Bool, if row ≠ fun _ => false then 1 else 0 := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ _u : Fin m, ∑ row : Fin m → Bool, (1 - if row = fun _ => false then 1 else 0) :=
        prod_congr rfl fun _ _ => sum_congr rfl fun row _ => by by_cases h : row = fun _ => false <;> simp [h]
    _ = 1 := prod_eq_one fun u _ => by simp [sum_sub_distrib, CharTwo.two_eq_zero (R := ZMod 2), u.pos.ne']

theorem reads_whole_grid {D : ℕ} (tree : HasDecisionTree (everyRow (m := m)) D) : m * m ≤ D := by
  by_contra! shallow
  have even := sum_eq_zero_of_degree (degree_of_decisionTree (tree.map fun b => if b then 1 else 0)) (by simpa using shallow)
  exact absurd (sum_everyRow.symm.trans even) (by decide)

end Grid

open Grid in
/-- **The comment after Corollary 9.2.** The function of the grid is `a / (a + b)`. -/
theorem rational_degree_gap : RationalDegreeGap := fun m => by
  refine ⟨m * m, everyRow, choices, fun x => choices x + emptyRows x, degree_choices, degree_choices.add degree_emptyRows,
    fun x => ?_, fun D tree => (sq m).trans_le (reads_whole_grid tree)⟩
  have a := choices_eq_zero_iff x
  have b := emptyRows_eq_zero_iff x
  cases h : everyRow x <;> simp [h] at a b <;> simp [a, b]

end AaronsonAmbainis
