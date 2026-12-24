import ThreeXors.Background.Library
import Foundations.Prob.Pairwise

/-! The kind of generator that is used to make the labels of a hint problem longer (Section 16.1). -/

open scoped Classical

namespace LongLabels
open Pke

/-- There is a generator from l bits to L bits that has at most T public coins and a circuit of size T, and whose
output, next to the coins, is (s, ε)-pseudorandom. -/
def Gen (l L T s : ℕ) (ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Finite W) (_ : Nonempty W) (X : W × V l → V L), len W ≤ T ∧ HasCirc X T ∧
    (law fun ω : W × V l => (ω.1, X ω)) ≈[s, ε] unif (W × V L)
end LongLabels
