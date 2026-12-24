import EarlyWarning.Statements.Tests
import EarlyWarning.Background.Columns
import EarlyWarning.Background.UniqueDecoding

/-!
# Prange's iteration is monotone (Example 5.9)

It finds the errors whenever they lie among the `r` chosen positions, unless the chosen columns are dependent.
-/

noncomputable section
namespace EarlyWarning

theorem prange_is_monotone : PrangeIsMonotone := fun coins => by
  rw [← sub_add_cancel (384 : ℝ) (1 / 2 ^ 15)]
  refine isMonotone_of_finds_inside (b := 32792) (fun H chosen => IsUnit (H.submatrix id chosen)) (Finset.univ.map ·)
    (fun _ => by rw [Finset.card_map, Finset.card_univ, card_row]) (fun H chosen independent e _ inside => ?_)
    (by rw [t_eq]; numerical) fun chosen => le_trans (by numerical) (pr_independent chosen)
  refine (ite_eq_left independent).trans (congrArg some (solveOn_mulVec independent fun i hi => ?_))
  exact not_not.1 fun h => hi (Finset.coe_map_subset_range _ _ (inside (mem_supp.2 h)))

end EarlyWarning
