import FourSphere.Semilinear.Search

/-!
# The tactic `semilinear`, with all its rules

The examples show what it does.
-/
namespace FourSphere

open Complexity Set Metric

/-- A map that is written with linear arithmetic is semilinear. -/
example (ε : ℚ) : IsSemilinearMap fun x : R 2 => if ‖x‖ ≤ ε then ![max (x 0) (x 1), 3 * x 0] else x := by semilinear

/-- So is whatever is defined from semilinear sets and maps with quantifiers over points. -/
example {f : R 3 → R 4} {A : Set (R 3)} (hf : IsSemilinearMap f) (hA : IsSemilinear A) :
    IsSemilinear (closure (f '' A) \ {y | ∃ x ∈ A, dist (f x) y < 1 / 2}) := by semilinear

/-- A first-order sentence about effective families can be decided. -/
example {f : ℕ → R 4 → R 5} {N : ℕ → Set (R 5)} (hf : EffectiveMap f) (hN : Effective N) :
    IsDecidable {n | IsOpenEmb (f n) (ball 0 n) (N (n + 1))} := by semilinear

end FourSphere
