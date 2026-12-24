import SpnFromLpn.Cipher
import SpnFromLpn.Explicit.Belt
import SpnFromLpn.Explicit.RoundFunction
import SpnFromLpn.Explicit.Trees
import Shared.Cryptography.Efficient

/-!
# The bit permutation is explicit

The trees, the round function and the belt are each computed in polynomial time. We show this with `PTime`, the shared
library's rules for building polynomial-time functions, from which it makes Turing machines.
-/

namespace SpnFromLpn
open Complexity

/-- A Turing machine prints `L_N` in polynomial time. -/
theorem wiring_explicit : Explicit wiring := by
  have width : PTime enc fun N : ℕ => N + 1 := by ptime
  have gates : PTime enc fun N => roundFunction (trees N) :=
    ptime_roundFunction width (ptime_trees (N := fun N => N) (by ptime))
  exact
    { long N := by have := lt_words N; omega
      short := Cryptography.polyBounded_of_pbound (ptime_boxes width gates).pbound
      polyTime := (ptime_belt width gates).polyTime }

end SpnFromLpn
