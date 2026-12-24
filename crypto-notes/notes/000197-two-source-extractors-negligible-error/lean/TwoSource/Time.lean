import TwoSource.Extractors
import TwoSource.Seeded.Time
import TwoSource.GoodSeeds.Time
import TwoSource.Condenser.Time

/-!
# Both extractors run in polynomial time

`PTime e f` says that `f a` can be computed in polynomial time from the code `e a`. The tactic `ptime` follows the shape
of a definition and applies the rule for each of its parts. The rules for the components are in their own folders.
-/

noncomputable section

namespace TwoSource

open Complexity

variable {α : Type*} {e : α → Tree} {n n' s r : α → ℕ} {x : ∀ a, BitString (n a)} {y : ∀ a, BitString (n' a)}

@[ptime] theorem ptime_twoExt (hs : PTime e s) (hr : PTime e r) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => twoExt (s a) (r a) (x a) (y a) := by
  unfold twoExt
  ptime

@[ptime] theorem ptime_nmExt (hs : PTime e s) (hr : PTime e r) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => nmExt (s a) (r a) (x a) (y a) := by
  unfold nmExt outputFor
  ptime

end TwoSource
