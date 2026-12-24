import Witness.Clause
import Witness.CodeMaps

/-! # SwiftEC on every input -/
namespace HashToGroup.Others
open Standards Baseline Small

def swift (p : Nat) [NeZero p] (l : List Nat) : Swift p :=
  let c := fun i => GF.ofNat p (l.getD i 0)
  ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12⟩

theorem swiftec_31 : grid (fun u t => swiftec (swift 31 swift31_15) u t ((u.val + t.val) % 2 = 1)) = swiftec31_15 := by
  decide +kernel

/-! ## The conditions on the constants of SwiftEC -/

/-- Which of the three conditions hold for the constants `l` and the curve with coefficient b. -/
def conditions (b : Nat) (l : List Nat) : List Bool :=
  [Clause fun h : (swift 31 l).Valid (curve 31 b) => h.conic, Clause fun h : (swift 31 l).Valid (curve 31 b) => h.isogeny,
    Clause fun h : (swift 31 l).Valid (curve 31 b) => h.poles]

/-- All hold for b = 15. They fail one at a time for another X, for another b, and on a curve with a point of order five. -/
theorem conditions_31 : conditions 15 swift31_15 = [true, true, true] ∧
    conditions 15 (swift31_15.set 2 0) = [false, true, true] ∧ conditions 14 swift31_15 = [true, false, true] ∧
    conditions 16 swift31_16 = [true, true, false] := by decide +kernel

/-- The numbers of the second condition, at one point for P-521. -/
theorem isogeny_521 : Clause fun h : (swift _ swift521).Valid E521 => h.isogeny 2 := by decide +kernel

end HashToGroup.Others
