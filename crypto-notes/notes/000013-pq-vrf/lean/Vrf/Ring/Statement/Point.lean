import Vrf.Ring.Statement.Function
import Vrf.Math.Ideal.Calc
import Vrf.Math.Tape
import Vrf.Core.Statement.Problems
import Common.Dist
import Common.Lattice
import Common.Tools.Same
/-! # A fixed function at a hashed point -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal

section
variable (W₀ : Ideal.World) (A D : Type) [Fintype A] [Fintype D] [Nonempty D] {K V : Type}
/-- The hash `H` of labels, and any further oracles. -/
@[reducible] def hashed : Ideal.World := (Ideal.World.table A D).prod W₀
variable {W₀ A D}
/-- F(k, H(a)) for a fixed function `f`, which may treat labels differently. -/
def atPoint (f : A → K → D → V) : Fn (hashed W₀ A D) K A V := fun k a =>
  (Calc.ask (W := hashed W₀ A D) (.inl a)).map (f a k)
end
/-- Marks the calls of the first oracle of a product and every call of the second family. -/
def firstOr {A B C : Type} : (A ⊕ B) ⊕ C → Bool := Sum.elim Sum.isLeft fun _ => true

end Vrf.Ring
