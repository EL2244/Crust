import Vrf.Ring.Statement.Scheme
import Vrf.Math.Ideal.Calc
import Common.Dist
/-! # The ring as a table, for a verifier that reads it (README, section 3) -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal

/-- The ring is its own root, and a path is a place in it. -/
def table (W : World) (V : Type) (N : ℕ) : Members W V where
  Ring := Fin N → V
  Root := Fin N → V
  Path := Fin N
  keys := List.ofFn
  root := Calc.pure
  opens g i v := Calc.pure (g i = v)
/-- No unlisted key has a place. -/
def TableExact : Prop := ∀ (W : World) (V : Type) (N : ℕ) (B), stray (table W V N) B = 0

end Vrf.Ring
