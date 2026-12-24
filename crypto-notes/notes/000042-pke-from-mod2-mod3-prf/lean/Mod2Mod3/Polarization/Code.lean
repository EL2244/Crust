import Shared.Complexity.Definitions.Bits
import Shared.Probability.Definitions

/-! # Parity checks and a hash

A code acts on many independent copies of our bit. We want one that reveals its hash to the key holder for one distribution of
patterns, and hides it for another. -/

namespace Mod2Mod3
open Complexity

/-- We hold one bit at each position. We publish their `checks`, and their `hash` goes into a label. The key holder knows
the pattern at each position, and tries to `decode` the hash from the patterns and the checks. -/
structure Code (Corner : Type) : Type 1 where
  (Pos Check : Type)
  [fintypePos : Fintype Pos] [fintypeCheck : Fintype Check]
  checks : (Pos → F2) → Check → F2
  hash : (Pos → F2) → F2
  decode : (Pos → Corner → F2) × (Check → F2) → F2

attribute [instance] Code.fintypePos Code.fintypeCheck

namespace Code
variable {Corner : Type} [Fintype Corner] [Nonempty Corner] (C : Code Corner)

/-- The numbers of positions and of checks, and the sizes of the three maps, are at most T. -/
structure Small (T : ℕ) : Prop where
  card_pos : Fintype.card C.Pos ≤ T
  card_check : Fintype.card C.Check ≤ T
  checks : HasCirc C.checks T
  hash : HasCirc C.hash T
  decode : HasCirc C.decode T

/-- If the patterns U are independent with the distribution P, and our bits are their entries at uniform corners, then
decoding fails with probability at most η. -/
def Reveals (P : Law (Corner → F2)) (η : ℝ) : Prop :=
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (U : C.Pos → Ω → Corner → F2), (∀ p, law (U p) = P) →
    ((unif ((C.Pos → Ω) × (C.Pos → Corner))).pr fun ω =>
      C.decode (fun p => U p (ω.1 p), C.checks fun p => U p (ω.1 p) (ω.2 p)) ≠ C.hash fun p => U p (ω.1 p) (ω.2 p)) ≤ η

/-- In the same experiment the hash is within η of uniform, given the checks and all the coins behind the patterns. -/
def Hides (P : Law (Corner → F2)) (η : ℝ) : Prop :=
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (U : C.Pos → Ω → Corner → F2), (∀ p, law (U p) = P) →
    Close η
      (law fun ω : (C.Pos → Ω) × (C.Pos → Corner) =>
        ((ω.1, C.checks fun p => U p (ω.1 p) (ω.2 p)), C.hash fun p => U p (ω.1 p) (ω.2 p)))
      (law fun ω : ((C.Pos → Ω) × (C.Pos → Corner)) × F2 =>
        ((ω.1.1, C.checks fun p => U p (ω.1.1 p) (ω.1.2 p)), ω.2))

end Code
end Mod2Mod3
