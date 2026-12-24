import ConcreteGap.Protocol.Defs

/-!
# A regular choice of classes and labels

Early stages have plenty of hidden entropy, so they can use deep classes, which are small and cheap. The *tower* of depth `D`
has four classes of depth `D` and two of each smaller depth down to 2. Each class is visited four times, so there are `8 D`
stages.
-/

namespace ConcreteGap
open Complexity

/-- The class of stage `j`. -/
def towerWord (D j : ℕ) : List F2 := (if j < 8 then 0 else 1) :: (List.replicate (D - 2 - (j / 8 - 1)) 0 ++ [((j / 4 : ℕ) : F2)])

/-- The label of stage `j`. -/
def towerLabel (j : ℕ) : List F2 := [j, (j / 2 : ℕ)]

/-- The tower, for positions of `a` bits. -/
def tower (D a columns : ℕ) : Layout := { a, columns, K := 8 * D, word := towerWord D, label := towerLabel }

end ConcreteGap
