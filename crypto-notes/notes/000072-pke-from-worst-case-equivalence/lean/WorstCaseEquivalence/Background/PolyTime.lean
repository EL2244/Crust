import Shared.Complexity.PolyTime.Binary.ZMod
import Shared.Complexity.PolyTime.Calculus.Blocks
import Shared.Complexity.PolyTime.Calculus.Budget
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Complexity.PolyTime.Search.Graphs

/-!
# How running times are proved

`PTime e f` says that one program computes `f a` from the code `e a` of the parameters in polynomial time. `PDec` is the
same for a predicate, `BTime` for a number in binary, and `PApprox` for drawing from a distribution to any precision. The
tactics `ptime` and `polytime` of the shared library prove such goals by following the shape of `f`. The library translates these
programs to Turing machines and back (`PTime.polyTime`, `PolyTimeIn.ptime`), so the statements speak only of machines.
-/
