import Frm.CmaWeak
import Frm.KeyRelSeed
import Games.N000010.Cma
/-! Two more games in which reductions of note 000010 end. Both are forgery given only the key, for another key or another verifier. -/
open Sylvanite Classical Games.Rational
namespace Games.N000010
variable {K Pb In Out HX HY : Type} (u : List HY) (hu : u ≠ [])

/-- The key comes with signatures on the messages `ms`, which the verifier refuses. -/
noncomputable def listed (gen : Skel.Dist K) (pub : K → Pb) (sg : K → In → Out) (vf : Pb → In → Out → Prog HX HY Bool) (ms : List In) :
    Rational.Scheme HX HY In (Pb × Table In Out) K Out where
  keygen := .coin gen fun k => .ret ((pub k, ms.map fun m => (m, sg k m)), k)
  sign _ k m := .ret (sg k m)
  verify p := Frm.Ev.outside ms vf p.1

/-- Weak forgery, where the messages are fixed before the key, is at most forgery from that longer key. -/
theorem weak_le_nma (gen : Skel.Dist K) (pub : K → Pb) (sg : K → In → Out) (vf : Pb → In → Out → Prog HX HY Bool) (ms k₀ s₀ o₀) (B) :
    ENNReal.ofReal (Frm.Ev.weak gen pub sg vf u ms B : ℚ) ≤
      rom (fun _ => entry u hu) (((listed gen pub sg vf ms).layer k₀ s₀).nma fun p => dice (toDice (fun _ => id) o₀ (B p.1 p.2))) true := by
  refine le_of_eq_of_le (congrArg (fun r : ℚ => ENNReal.ofReal r) ?_) (nma_toDice _ k₀ s₀ u hu o₀ fun p => B p.1 p.2)
  simp only [Frm.Ev.weak, chance, Rational.Scheme.nma, listed, Skel.Dist.Pr, Skel.Prog.bind, run, E_bind]; rfl

variable {Pt X Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y] (S : Frm.Sig.Sigma K X Y In HX HY)

/-- `koBy` is at most forgery from the key alone against the verifier `vf`. -/
theorem koBy_le_nma (vf : Frm.Sig.Pub Pt Y → In → Y × X → Prog HX HY Bool) (k₀ s₀ o₀) (B) :
    ENNReal.ofReal (Frm.Sig.koBy S vf u B : ℚ) ≤ rom (fun _ => entry u hu)
      ((({ sigma S with verify := fun y => vf (.key y) } : Rational.Scheme ..).layer k₀ s₀).nma fun y => dice (toDice (fun _ => id) o₀ (B y))) true := by
  refine le_of_eq_of_le (congrArg (fun r : ℚ => ENNReal.ofReal r) ?_) (nma_toDice _ k₀ s₀ u hu o₀ B)
  simp only [Frm.Sig.koBy, chance, Rational.Scheme.nma, sigma, Skel.Prog.out, Skel.Dist.Pr, Skel.Prog.bind, run, E_map, E_bind, E_pure, id]

end Games.N000010
