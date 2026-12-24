import TwoSource.Seeded
import Shared.Probability.Extractors.Time
import Shared.Complexity.PolyTime.Calculus.Strings

/-!
# The standard components take polynomial time
-/

noncomputable section

namespace TwoSource

open Complexity

universe u

variable {α : Type u} {e : α → Tree} {n d b s m i : α → ℕ} {x : ∀ a, BitString (n a)}

@[ptime] theorem ptime_seededExt {seed : ∀ a, BitString (d a)} (hs : PTime e s) (hm : PTime e m) (hx : PTime e x)
    (hseed : PTime e seed) : PTime e fun a => seededExt (s a) (m a) (x a) (seed a) := by
  unfold seededExt
  polytime

@[ptime] theorem ptime_hash {key : ∀ a, BitString (b a)} (hkey : PTime e key) (hx : PTime e x) :
    PTime e fun a => hash (key a) (x a) := by
  have hb := PTime.of_listed_fin hkey.listed
  unfold hash
  polytime

@[ptime] theorem ptime_sample (hd : PTime e d) (hx : PTime e x) (hi : PTime e i) :
    PTime e fun a => sample (d a) (x a) (i a) := by
  unfold sample
  polytime

end TwoSource
