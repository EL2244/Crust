import Vrf.Math.Numeric.Tails
/-! # The tests pass on true inequalities and fail on false ones -/
namespace Vrf.Numeric
open Real Ex

/-- Three digits of e and π are certified, a false bound on e is refused, and a table of tails passes only with the right entries. -/
def Controls : Prop := (2.718 < rexp 1 ∧ π ≤ 3.142) ∧ test 30 true (.frac 2719 1000) (.exp (.int 1)) ⟨0, 0⟩ = false ∧
  tails 40 100 1 2 [60, 11] = true ∧ tails 40 100 1 2 [61, 11] = false ∧ tails 40 100 1 2 [60] = false
theorem controls : Controls := ⟨⟨lt 30 (by decide +kernel), le 30 (by decide +kernel)⟩, by decide +kernel⟩
end Vrf.Numeric
