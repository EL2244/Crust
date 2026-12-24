import Quant.Real.Cplx
import Games.Rational.Game
/-! The chance of an algorithm with complex amplitudes in a game of the form `play`, as note 000007 defines it. Core Lean. -/
namespace Games.N000007
open Games.Rational Skel.QL
variable {X Y C A O W : Type} [DecidableEq X] {G : Skel.Q.Reg X Y}

/-- `l` reads the table through the commands of the game. -/
noncomputable def weight (u : List Y) (st : W → C → Prog X Y (A × W)) (w : W) (won : O → W → Prog X Y Bool)
    (l : Prog X Y (X → Y) → Prog C A (X → Y)) (T : CP G C A O) : Sig.Real :=
  ER ((l (Skel.Q.readAll G.y0 (G.pts ++ G.pts))).run (wrap st (lazy u)) (w, [])) fun r =>
    T.run r.1 (wrap st (lazy u)) (fun r => ((won r.1 r.2.1).run (lazy u) r.2.2).Pr (·.1)) (up G G.v0, fun _ => 0) r.2

omit [DecidableEq X] in
/-- No entries are written over the oracle. -/
def Plain : CP G C A O → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, Plain (k a)
  | .coin _ k => ∀ b, Plain (k b)
  | .meas _ k => ∀ o, Plain (k o)
  | .qry u k => u = [] ∧ Plain k

end Games.N000007
