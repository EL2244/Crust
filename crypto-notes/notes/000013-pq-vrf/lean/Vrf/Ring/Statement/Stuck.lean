import Vrf.Ring.Statement.Code
import Vrf.Vole.Statement.Complete
/-! # Challenges that open the code's tree -/
noncomputable section
namespace Vrf.Ring.Code
open Vrf.Vole
/-- At least 2 · 743^11 of the 2^121 challenges, a share above 2^-15.1, are not zero and need at most 106 seeds. -/
def ShortShare : Prop := 2 * 743 ^ 11 ≤ Nat.card {c : G.Chal // c ≠ 0 ∧ Fits G (heap 2, heap 3) 106 c} ∧ Nat.card G.Chal = 2 ^ 121
end Vrf.Ring.Code
