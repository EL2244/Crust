import Problems.Defs
import Quant.Model
import Games.Rational.Spare
/-! The meaning that note 000007 gives to its quantum solvers. -/
namespace Games.N000007
open Games.Rational Problems Skel.Q Classical
variable {X α : Type} {G : Reg X Y}

/-- The output of a solver all of whose points belong to a random oracle of its own. -/
noncomputable def alone (T : QP G X Y α) : Dist α := ((T.den id).run (lazy (FinSum.univ Y)) []).map (·.1)

/-- A solver of which the points that `inH` names are inputs of H. -/
noncomputable def beside (inH : X → Option Bytes) (T : QP G X Y α) : Prog Bytes Y α :=
  ((T.den id).via (spare (FinSum.univ Y) inH) []).map (·.1)

end Games.N000007
