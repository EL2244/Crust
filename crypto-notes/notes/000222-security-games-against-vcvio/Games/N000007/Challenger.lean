import Games.Rational.Lattice
import Games.Rational.Quantum
import Signer.Game
/-! The challenger of the game of note 000007 in the model of note 000005. -/
open Sylvanite Sylvanite.Quantum Games.Rational Games.Lattice Classical
namespace Games.N000007

open MlDsa in
/-- The challenger passes a command `xof` on to the oracle, which is the last premise of `weight_eq` and `den_le`. -/
theorem xof_passes {X : Type} (run : X → Signer.Exec) (x : X) (r₀ p w) :
    (Comp.query (R := fun _ : Signer.Cmd × X => Ans) (.xof p, x) fun | .y y => .pure y | _ => .pure fun _ => 0).sim
      (fun c w => dice (toDice (R := fun _ => Y) (fun _ => id) r₀ (Signer.step (run c.2) w c.1))) w = .query p fun y => .pure (y, w) := rfl

end Games.N000007
