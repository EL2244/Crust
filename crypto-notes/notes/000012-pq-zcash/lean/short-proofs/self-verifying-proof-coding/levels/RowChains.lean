import JohnsonRows
import InnerRows
import CubeRootRows
import UniqueRows
import SealRows
import RealisedAgreement
/-! What Row.Holds leaves free: the target, the numbers of merged claims and of roots, and the links between consecutive levels. -/
set_option maxRecDepth 100000
namespace FoldTowerTests
def Row.lst (x : Row) : ℕ := match x.wn with | .count .. => x.J | _ => 1
def Row.own (x : Row) : Bool := x.lq = 192 ∧ x.m = x.t + 1 ∧ x.roots = 2 ∧ x.j = 0 ∧ x.gl = 0 ∧ ∃ d < 20, x.n = x.t * 2 ^ d
/-- levels of one shape; the second level of an inner proof holds 13 or 15 of 16 rows -/
def link : List Row → Bool
  | [] => false
  | [x] => x.own ∧ x.Lp = 1
  | x :: y :: r => x.own ∧ x.Lp = y.lst ∧ (x.k = 2 ^ y.R * y.k ∨ y.R = 4 ∧ (x.k = 13 * y.k ∨ x.k = 15 * y.k)) ∧ x.l = x.R + y.l ∧ link (y :: r)
def cut : List ℕ → List Row → List (List Row)
  | [], _ => []
  | a :: s, l => l.take a :: cut s (l.drop a)
theorem johnson_link : (cut [3, 3, 3, 2] rowsJohnson ++ [rowsHistory, rowsService, rowsSeal]).all link = true ∧
    ∀ x ∈ rowsJohnson ++ rowsHistory ++ rowsService ++ rowsSeal, 132 ≤ x.target := by decide +kernel
theorem cube_link : (cut [3, 3, 3, 2, 3, 3] rowsCube).all link = true ∧ ∀ x ∈ rowsCube, x.target = 132 ∧ x.gf = 0 := by decide +kernel
theorem unique_link : (cut [3, 3, 3, 3, 3, 2] rowsUnique).all link = true ∧ ∀ x ∈ rowsUnique, x.target = 132 ∧ x.gf = 0 := by decide +kernel
theorem realised_rows : johnsonChains.flatMap Chain.rows = rowsJohnson ++ rowsHistory ++ rowsService := rfl
#print axioms johnson_link
#print axioms unique_link
#print axioms cube_link
end FoldTowerTests
