import Frm.SelGame
import Frm.GameSecDef
import Games.Rational.Game
/-! Games of note 000010 without a counterpart in VCVio, as instances of `play`, which `Games/Rational/Problems.lean` translates
into the programs of note 000005. Core Lean. -/
namespace Games.N000010
open Games.Rational Classical Frm
variable {K X Pb Pp In Out Sg Q Y V HX HY : Type} (u : List HY)

/-- Forgery with presignatures. -/
theorem preEuf_eq (F : Pre.Two X Pb Pp In Out HX HY) (vf : Pb → In → Sg → Prog HX HY Bool) (B) : Pre.preEuf F vf u B = F.gen.E fun k =>
    chance u (play (Pre.oracles F k) (fun _ => none, [], []) (fun o s => if o.1 ∈ s.2.2 then .ret false else vf (F.pub k) o.1 o.2) (B (F.pub k))) := by
  simp only [Pre.preEuf, chance, play, Skel.Prog.out, Skel.Dist.Pr, E_map, E_bind, E_pure, id]

/-- Forgery against a stateful hash-based scheme, with leaves in the order that the adversary chooses. -/
theorem lms_eq {h p w : Nat} (L : Pre.Lms h p w V In HX HY) (ver B) : L.euf ver u B = L.seeds.E fun x =>
    chance u (play (L.signer x) ([], []) (fun o s => if o.1 ∈ s.2 then .ret false else ver (L.root x) o.1 o.2) (B (L.root x))) := by
  simp only [Pre.Lms.euf, chance, play, Skel.Prog.out, Skel.Dist.Pr, E_map, E_bind, E_pure, id]

/-- Games that hide a bit, with one challenge. -/
theorem single_eq (G : Sec K In Q Y HX HY) (F : Alg K Pb In Out HX HY) (B b) : G.single F u B b = F.gen.E fun k =>
    chance u (play (G.oracles F k b) ([], none) (fun g s => .ret (g && !decide (G.Void s.2 (· ∈ s.1)))) (B (F.pub k))) := by
  simp only [Sec.single, chance, play, Skel.Prog.out, Skel.Prog.map, Skel.Dist.Pr, E_map, E_bind, E_pure, id]

end Games.N000010
