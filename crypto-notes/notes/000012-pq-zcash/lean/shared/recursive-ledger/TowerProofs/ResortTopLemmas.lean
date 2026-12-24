import TowerProofs.LiftTop
import TowerProofs.ResortTopEvaluators
/-! The top verifier with fingerprint, two lanes, mask and lift. Statement as for refML. Definitions only. -/
namespace TowerProofs.ReferenceVerifier
open Fmt IndexMaps
namespace Fmt
variable (f : Fmt) (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) (D : Pads) (c12 lb la : ℕ)
def sortT (S : LV) : G ((ℕ → CmT × PV) × List PV) := let s := S.toArray; let k := k1L f + k2S f lb
  raw (f.gg + lb + f.X) 3 >>= fun d => let de := g d 1; let ep := g d 0 + g d 2; let F := fun i => dot [(de, s.getD (2 * i + 1) 0)] (s.getD (2 * i) 0)
  gbR (f.treeT sw sp (ktT f lb) (fun k => kpT f (lb + 4) (k + 4)) (f.gg + lb) [] (pc (prT (fun i => dot [(s.getD (2 * (2 ^ (f.gg + lb) + 2 ^ la + i)) 0, ep)] (g d 0) + F i) (f.gg + lb) 0))) fun o => let c := o.1
  rcv 1 >>= fun y => f.pq sw (k + 1) la (pM sw k y 0) >>= fun q => rcv 1 >>= fun w => gres (q.2 + mleT F q.1 (2 ^ (f.gg + lb)) • pM sw (k + 1 + 2 * la) w 0) <|
  gbR (f.treeT sw sp (fun k => ktL f lb la k + k2S f lb) (kpT f (lb + 4)) 4 c (pM sw (k + 1 + 2 * la) w 0)) fun t =>
  let E := fun e => (⟨c.take f.gg, fun rho => eqp (List.replicate (f.sp - 4 - lb + 2) 0 ++ (c.drop f.gg ++ [e])) rho * dot [(g rho (f.sp - 1), de + 1)] 1, fun _ => 0⟩ : CmT)
  let a := ({ E 0 with κ := fun rho => ep * (1 + g c (f.gg + lb - 1)) * eqp (List.replicate (f.sp - 4 - lb) 0 ++ (c.take (f.gg + lb - 1) ++ [1, 0, 0, 0, 0]).drop f.gg) rho }, o.2 + pc (dot [(g c (f.gg + lb - 1), g d 0 + g d 2)] (g d 0))); let b := (E 1, pM sw k y 0)
  let z := ((⟨t.1.take f.gg, fun _ => 0, eqp (List.replicate (f.sp - 4 - lb) 0 ++ t.1.drop f.gg)⟩ : CmT), t.2 + pc (mleT (fun t => if t < la then 1 + g q.1 t else if t < 15 then 1 else 0) (t.1.drop (f.gg + lb)) 0))
  pure (fun k => if k = 0 then a else if k = 1 then b else z, [])
def midS (S : LV) : G (((LV → Tm) × Tm) × List PV) := let sw := fun i => brev f.sp (D.lw i); let sp := fun i j => brev f.sp (D.lp i j); let sq := fun i => 256 * bmT f + i
  (raw (5 + f.X) (9 + f.NT + 13) >>= fun t => f.layersL sw sp 3 t (pc 0)) >>= fun l => f.sortT sw sp lb la S >>= fun t => rcv 4 >>= fun u =>
  raw (lg (f.gg + max f.sp (19 + f.gg + lb)) + f.X) (f.sp + f.gg + 1) >>= fun d => let r := (l.2 ++ t.2).length; let p := (pw (g d (f.sp + f.gg)) (r + 4 + 3 + 1)).tail
  let F := psum (r + 4 + 3) fun i => g p i • if i < r then (l.2 ++ t.2).getD i (pc 0) else if i < r + 4 then (l.1 (i - r)).2 else (t.1 (i - (r + 4))).2
  gbR (f.postL sq S (3 + 1) (fun k => if k < 3 then g p (r + 4 + k) else 1)
    (fun k => if k < 3 then (t.1 k).1 else ⟨sl d f.sp f.gg, { f with cls := fun s => if s = 12 then c12 else f.cls s }.omega d, dual F⟩)
    (pc (pz F) + psum (r + 4 + 3) fun i => g p i • if i < r then pc 0 else if i < r + 4 then pM sq 0 u (i - r) else pc 0)) fun y =>
  f.batchT sq (26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) (fun i => if i = 0 then y.2 else if i = 1 then pc 0 else pM sq 0 u (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨fun _ => 0, fun _ => 0, f.w1T y.1.2⟩ else (l.1 (i - 2)).1
/-- nw words a column, xT = its value at the eight folds -/
def runMS (q : Lv) (nw : ℕ) (xT : LV → Tm → LV → Tm) : G (Tm × LV × LV) := { f with LN := f.LN + 1 }.pins 0 0 q >>= fun P => new f.ns (.stm 1 · f.ns) >>= fun S => say (.lag 14) >>= fun _ =>
  f.midS D c12 lb la S >>= fun b => f.foldT (fun i => 256 * bmT f + i) q (54 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) P b.1.2 b.2 >>= fun x => f.pins 1 x.1.length (f.lv.getD 1 q) >>= fun P' =>
  raw q.gq (q.t + (q.t + 3) / 4 + q.np) >>= fun o => new (nw * q.t) (.opn 0 nw ((qsT q o).map bitM)) >>= fun w =>
  (f.levels f.lv.tail 1 P' x.1 (ip ((R q.t).map fun i => xT x.1 x.2.2.2.1 (sl w (nw * i) nw)) o (ip (o.drop (q.t + (q.t + 3) / 4)) x.2.2.2.2 (Fmt.quad (pz x.2.1) x.2.2.1 x.2.2.2.1))) >>=
    f.tl (f.wts q 7 P.1 o) fun GV => [(x.2.2.2.1 + 1, b.1.1 GV), (x.2.2.2.1, dual x.2.1 (GV.drop 7))]) >>= fun z => pure (x.2.2.2.1, z)
def refMS (cs : Bool) : List Ins := let q := f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩
  ((if cs then rcv 37 >>= fun KY => f.runMS D c12 lb la q 38 (f.xM KY) else f.runMS D c12 lb la q 33 f.xU) 0).2.2
end Fmt
end TowerProofs.ReferenceVerifier
