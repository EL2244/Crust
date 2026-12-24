import TowerProofs.MaskedTop
import TowerProofs.MaskedTopEvaluators
/-! The masked top verifier (with or without sealed columns) without fingerprint, with the lift, as a generator. Statement = the list filled with zeros to 2^(g + lb) pairs, then the anchors filled to 2^la pairs. -/
namespace TowerProofs.ReferenceVerifier
open Fmt IndexMaps
structure CmT where
  c : LV
  (o κ : LV → Tm)
/-- first coin = top bit -/
def mleT (F : ℕ → Tm) : LV → ℕ → Tm
  | [], i => F i
  | r :: l, i => let a := mleT F l i; dot [(r, a + mleT F l (i + 2 ^ l.length))] a
namespace Fmt
variable (f : Fmt) (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ)
def wKH (c rp : LV) (j : ℕ) (p : LV) : Tm := eeT j rp.reverse ((p.drop 9).take f.gg) * eeT j (c.take 9).reverse (icT p) *
  sum ((R (2 ^ (lg f.nu + 1))).map fun u => fr (eqb (c.drop 9).reverse u) j * (unit f.C f.H 0 (4 * f.C) u).elim 0 fun U => eqb (p.drop (9 + f.gg)) (U + shU f))
def wPH (r b : LV) (j : ℕ) (p : LV) : Tm := let re := (r.drop 3).take f.NT
  eeT j (r.drop (3 + f.NT) ++ r.take 3).reverse (icT p) * (eeT j (re.drop (re.length - f.gg)).reverse ((p.drop 9).take f.gg) * sum ((R (2 ^ b.length)).map fun s =>
    sum ((R f.C).map fun u => fr (eqb b.reverse s * eqb (re.take (re.length - f.gg)).reverse u) j * eqb (p.drop (9 + f.gg)) (4 * u + s + shU f))))
def slotL (k l : ℕ) (a : LV × Tm) (v : PV) : G ((ClT × PV) × List PV) := f.pq sw k (IndexMaps.ns l) v >>= fun b => let r := rot (9 + f.NT) a.1
  pure ((⟨uL l ⟨0, FP (9 + f.NT) r a.2 [] [], [], [g b.1 0, g b.1 1], [], []⟩, fun _ => 0, f.wPH (r.take (9 + f.NT)) b.1⟩, b.2), [])
def layersL : ℕ → LV → PV → G ((ℕ → ClT × PV) × List PV)
  | 0, x, v => gbR (f.frontT sw sp (klp f 0) 0 x v) fun a => gbR (f.slotL sw (klp f 0 + 2 * (9 + f.NT) + 29) 0 a.1 a.2) fun c => pure (fun _ => c, [])
  | l + 1, x, v => let k := klp f (l + 1) + 2 * (9 + f.NT) + 29
      gbR (f.frontT sw sp (klp f (l + 1)) (l + 1) x v) fun a => rcv 1 >>= fun m => f.pq sw (k + 1) 13 (pM sw k m 0) >>= fun q => rcv 1 >>= fun b =>
      gres (q.2 + tabT (3 + (l + 1)) (FP (9 + f.NT) (rot (9 + f.NT) a.1.1) a.1.2 (eqt (q.1.drop 7)) (eqt (q.1.take 7))) • pM sw (k + 27) b 0) <| gbR (f.slotL sw (k + 28) (l + 1) a.1 (a.2 + pM sw k m 0)) fun c =>
      gbR (layersL l (a.1.1.take (9 + f.NT) ++ q.1) (pM sw (k + 27) b 0)) fun o => pure (fun j => if j = l + 1 then c else o j, [])
def postL (S : LV) (t : ℕ) (b : ℕ → Tm) (x : ℕ → CmT) (v : PV) : G (((ClT × LV) × PV) × List PV) := f.pcub sw 4 f.gg v >>= fun y => f.pcub sw (4 + 3 * f.gg) f.sp y.2 >>= fun r => rcv 4 >>= fun m =>
  let M := fun i => if i < 2 then pc (g m i) else pM sw (4 + 3 * f.gg + 3 * f.sp - 2) m i
  gres (r.2 + (sum ((R t).map fun k => b k * eqp (x k).c y.1 * (x k).o r.1) • (pc (g m 0 * g m 1) + M 2) + sum ((R t).map fun k => b k * eqp (x k).c y.1 * (x k).κ r.1) • M 3)) (raw (1 + f.X) 2 >>= fun t =>
  f.pq sw (4 + 3 * f.gg + 3 * f.sp + 2) (10 + lg f.nu) (psum (2 ^ 2) fun i => eqb t.reverse i • M i) >>= fun c => let a := f.tailCl 0 (eqt t) r.1 c.1 y.1
  pure (((⟨f.uK [] a, fun u => g a.ls 1 * pK (f.pubs S a.rl) u, f.wKH c.1 y.1⟩, c.1), c.2), []))
variable (D : Pads) (c12 lb la : ℕ)
def liftT (S : LV) : G ((ℕ → CmT × PV) × List PV) := let s := S.toArray; let k := k1L f
  raw (5 + f.X) (f.gg + lb + 1) >>= fun d => let c := d.take (f.gg + lb); let de := g d (f.gg + lb); let F := fun i => dot [(de, s.getD (2 * i + 1) 0)] (s.getD (2 * i) 0)
  rcv 1 >>= fun y => f.pq sw (k + 1) la (pM sw k y 0) >>= fun q => rcv 1 >>= fun w => gres (q.2 + mleT F q.1 (2 ^ (f.gg + lb)) • pM sw (k + 1 + 2 * la) w 0) <|
  gbR (f.treeT sw sp (ktL f lb la) (fun k => kpT f 4 (f.gg + k)) 4 c (pM sw (k + 1 + 2 * la) w 0)) fun t =>
  let E := fun e => (⟨c.take f.gg, fun rho => eqp (List.replicate (f.sp - 4 - lb + 2) 0 ++ (c.drop f.gg ++ [e])) rho * dot [(g rho (f.sp - 1), de + 1)] 1, fun _ => 0⟩ : CmT)
  let a := (E 0, pc (mleT F c 0)); let b := (E 1, pM sw k y 0)
  let z := ((⟨t.1.take f.gg, fun _ => 0, eqp (List.replicate (f.sp - 4 - lb) 0 ++ t.1.drop f.gg)⟩ : CmT), t.2 + pc (mleT (fun t => if t < la then 1 + g q.1 t else if t < 15 then 1 else 0) (t.1.drop (f.gg + lb)) 0))
  pure (fun k => if k = 0 then a else if k = 1 then b else z, [])
def midL (S : LV) : G (((LV → Tm) × Tm) × List PV) := let sw := fun i => brev f.sp (D.lw i); let sp := fun i j => brev f.sp (D.lp i j); let sq := fun i => 256 * bmT f + i
  (raw (5 + f.X) (9 + f.NT + 13) >>= fun t => f.layersL sw sp 3 t (pc 0)) >>= fun l => f.liftT sw sp lb la S >>= fun t => rcv 4 >>= fun u =>
  raw (lg (f.gg + max f.sp 19) + f.X) (f.sp + f.gg + 1) >>= fun d => let r := (l.2 ++ t.2).length; let p := (pw (g d (f.sp + f.gg)) (r + 4 + 3 + 1)).tail
  let F := psum (r + 4 + 3) fun i => g p i • if i < r then (l.2 ++ t.2).getD i (pc 0) else if i < r + 4 then (l.1 (i - r)).2 else (t.1 (i - (r + 4))).2
  gbR (f.postL sq S (3 + 1) (fun k => if k < 3 then g p (r + 4 + k) else 1)
    (fun k => if k < 3 then (t.1 k).1 else ⟨sl d f.sp f.gg, { f with cls := fun s => if s = 12 then c12 else f.cls s }.omega d, dual F⟩)
    (pc (pz F) + psum (r + 4 + 3) fun i => g p i • if i < r then pc 0 else if i < r + 4 then pM sq 0 u (i - r) else pc 0)) fun y =>
  f.batchT sq (26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) (fun i => if i = 0 then y.2 else if i = 1 then pc 0 else pM sq 0 u (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨fun _ => 0, fun _ => 0, f.w1T y.1.2⟩ else (l.1 (i - 2)).1
/-- nw words a column, xT = its value at the eight folds -/
def runML (q : Lv) (nw : ℕ) (xT : LV → Tm → LV → Tm) : G (Tm × LV × LV) := { f with LN := f.LN + 1 }.pins 0 0 q >>= fun P => new f.ns (.stm 1 · f.ns) >>= fun S => say (.lag 14) >>= fun _ =>
  f.midL D c12 lb la S >>= fun b => f.foldT (fun i => 256 * bmT f + i) q (54 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) P b.1.2 b.2 >>= fun x => f.pins 1 x.1.length (f.lv.getD 1 q) >>= fun P' =>
  raw q.gq (q.t + (q.t + 3) / 4 + q.np) >>= fun o => new (nw * q.t) (.opn 0 nw ((qsT q o).map bitM)) >>= fun w =>
  (f.levels f.lv.tail 1 P' x.1 (ip ((R q.t).map fun i => xT x.1 x.2.2.2.1 (sl w (nw * i) nw)) o (ip (o.drop (q.t + (q.t + 3) / 4)) x.2.2.2.2 (Fmt.quad (pz x.2.1) x.2.2.1 x.2.2.2.1))) >>=
    f.tl (f.wts q 7 P.1 o) fun GV => [(x.2.2.2.1 + 1, b.1.1 GV), (x.2.2.2.1, dual x.2.1 (GV.drop 7))]) >>= fun z => pure (x.2.2.2.1, z)
def refML (cs : Bool) : List Ins := let q := f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩
  ((if cs then rcv 37 >>= fun KY => f.runML D c12 lb la q 38 (f.xM KY) else f.runML D c12 lb la q 33 f.xU) 0).2.2
end Fmt
end TowerProofs.ReferenceVerifier
