import TowerProofs.UnsealedMaskedFormats
import TowerProofs.PlainTopSound
import TowerProofs.MaskedTopFixedFormat
/-! The masked top verifier (with or without sealed columns) with fingerprint, as a generator. A padded value is a function of the terms given to the pads: 0 reads its public part, an eq table its dual. -/
namespace TowerProofs.ReferenceVerifier
open Fmt IndexMaps
def PV := (ℕ → Tm) → Tm
instance : Add PV := ⟨fun a b u => a u + b u⟩
instance : SMul Tm PV := ⟨fun t a u => t * a u⟩
def pc (t : Tm) : PV := fun _ => t
def pM (sw : ℕ → ℕ) (k : ℕ) (m : LV) (i : ℕ) : PV := fun u => g m i + u (sw (k + i))
def psum (n : ℕ) (F : ℕ → PV) : PV := fun u => sum ((R n).map (F · u))
def pmul (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) (k : ℕ) (m : LV) : PV := fun u => dot [(g m 0, g m 1), (g m 0, u (sw (k + 1))), (g m 1, u (sw (k + 0)))] (u (sp (k + 0) (k + 1)))
def eqb : LV → ℕ → Tm
  | [], i => if i = 0 then 1 else 0
  | r :: l, i => (if i % 2 = 0 then r + 1 else r) * eqb l (i / 2)
def eeT (j : ℕ) (a b : LV) : Tm := prod 1 ((a.zip b).map fun y => fr y.1 j + y.2 + 1)
def pz (x : PV) : Tm := x fun _ => 0
def dual (x : PV) (r : LV) : Tm := x (eqb r) + pz x
def gres {α} (r : PV) (k : G (α × List PV)) : G (α × List PV) := k >>= fun a => pure (a.1, r :: a.2)
def gbR {α β} (p : G (α × List PV)) (f : α → G (β × List PV)) : G (β × List PV) := p >>= fun a => f a.1 >>= fun b => pure (b.1, a.2 ++ b.2)
structure ClT where
  (U pb : LV → Tm)
  w : ℕ → LV → Tm
namespace Fmt
variable (f : Fmt) (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ)
def prd (d b N : ℕ) (F : ℕ → PV → LV → Tm → PV) (v : PV) : G (LV × PV) := rep (fun i s => rcv d >>= fun m => f.ch b >>= fun r => pure (s.1 ++ [r], F i s.2 m r)) N 0 ([], v)
def pq (k N : ℕ) : PV → G (LV × PV) := f.prd 2 1 N fun i v m r => let M := pM sw (k + 2 * i) m; M 0 + r • (v + M 1 + r • M 1)
def pe (k N : ℕ) (x : LV) : PV → G (LV × PV) := f.prd 2 1 N fun i v m r => let M := pM sw (k + 2 * i) m; v + g x i • (M 0 + M 1) + r • (M 0 + r • M 1)
def pcub (k N : ℕ) : PV → G (LV × PV) := f.prd 3 2 N fun i v m r => let M := pM sw (k + 3 * i) m; M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))
def wKT (c rp : LV) (j : ℕ) (p : LV) : Tm := eeT j rp.reverse ((p.drop 9).take f.gg) * eeT j (c.take 9).reverse (icT p) *
  sum ((R (2 ^ (lg f.nu + 1))).map fun u => fr (eqb (c.drop 9).reverse u) j * (unit f.C f.H 0 (4 * f.C) u).elim 0 fun U => eqb (p.drop (9 + f.gg)) (U + 4))
def wPT (r b : LV) (j : ℕ) (p : LV) : Tm := let re := (r.drop 3).take f.NT
  eeT j (r.drop (3 + f.NT) ++ r.take 3).reverse (icT p) * (eeT j (re.drop (re.length - f.gg)).reverse ((p.drop 9).take f.gg) * sum ((R (2 ^ b.length)).map fun s => fr (eqb b.reverse s) j * eqb ((p.drop (9 + f.gg)).take 2) s) *
    sum ((R f.C).map fun u => fr (eqb (re.take (re.length - f.gg)).reverse u) j * eqb (p.drop (11 + f.gg)) (u + 1)))
def w1T (c : LV) (j : ℕ) (p : LV) : Tm := eeT j ((c.drop 2).take 7).reverse (icT p) * (fr (g c 0 * g c 1) j * (eqb (p.drop 9) (bmT f) * g (icT p) 7 * g (icT p) 8))
def frontT (k l : ℕ) (x : LV) (v : PV) : G (((LV × Tm) × PV) × List PV) := f.pe sw k (9 + f.NT + 13) x v >>= fun a => rcv 3 >>= fun m => let M := pM sw (k + 2 * (9 + f.NT + 13)) m
  gres (a.2 + (pmul sw sp (k + 2 * (9 + f.NT + 13)) m + M 2)) (f.ch 2 >>= fun al => let r := rot (9 + f.NT) a.1
    pure (((a.1, al), M 2 + al • (M 0 + al • M 1) + pc (tabT (7 + l) (FP (9 + f.NT) r al [1] (f.cfv l (f.euP r) (eqt (sl r (3 + f.NT) 6)))))), []))
def slotT (k l : ℕ) (a : LV × Tm) (v : PV) : G ((ClT × PV) × List PV) := f.pq sw k (IndexMaps.ns l) v >>= fun b => let r := rot (9 + f.NT) a.1
  pure ((⟨uL l ⟨0, FP (9 + f.NT) r a.2 [] [], [], [g b.1 0, g b.1 1], [], []⟩, fun _ => 0, f.wPT (r.take (9 + f.NT)) b.1⟩, b.2), [])
def layersT : ℕ → LV → PV → G ((ℕ → ClT × PV) × List PV)
  | 0, x, v => gbR (f.frontT sw sp (klp f 0) 0 x v) fun a => gbR (f.slotT sw (klp f 0 + 2 * (9 + f.NT) + 29) 0 a.1 a.2) fun c => pure (fun _ => c, [])
  | l + 1, x, v => let k := klp f (l + 1) + 2 * (9 + f.NT) + 29
      gbR (f.frontT sw sp (klp f (l + 1)) (l + 1) x v) fun a => rcv 1 >>= fun m => f.pq sw (k + 1) 13 (pM sw k m 0) >>= fun q => rcv 1 >>= fun b =>
      gres (q.2 + tabT (3 + (l + 1)) (FP (9 + f.NT) (rot (9 + f.NT) a.1.1) a.1.2 (eqt (q.1.drop 7)) (eqt (q.1.take 7))) • pM sw (k + 27) b 0) <| gbR (f.slotT sw (k + 28) (l + 1) a.1 (a.2 + pM sw k m 0)) fun c =>
      gbR (layersT l (a.1.1.take (9 + f.NT) ++ q.1) (pM sw (k + 27) b 0)) fun o => pure (fun j => if j = l + 1 then c else o j, [])
def treeT (kt kp : ℕ → ℕ) : ℕ → LV → PV → G ((LV × PV) × List PV)
  | 0, x, v => pure ((x, v), [])
  | k + 1, x, v => f.pe sw (kt k) x.length x v >>= fun r => rcv 2 >>= fun m => gres (r.2 + pmul sw sp (kp k) m) (f.ch 0 >>= fun t => treeT kt kp k (r.1 ++ [t]) (pM sw (kp k) m 0 + t • (pM sw (kp k) m 0 + pM sw (kp k) m 1)))
def postT (S w0 w1 : LV) (o0 o1 κ : LV → Tm) (b : Tm) (v : PV) : G (((ClT × LV) × PV) × List PV) := f.pcub sw 4 f.gg v >>= fun y => f.pcub sw (4 + 3 * f.gg) f.sp y.2 >>= fun r => rcv 4 >>= fun m =>
  let M := fun i => if i < 2 then pc (g m i) else pM sw (4 + 3 * f.gg + 3 * f.sp - 2) m i; let e := eqp w0 y.1
  gres (r.2 + ((e * o0 r.1 + b * eqp w1 y.1 * o1 r.1) • (pc (g m 0 * g m 1) + M 2) + (e * κ r.1) • M 3)) (raw (1 + f.X) 2 >>= fun t =>
  f.pq sw (4 + 3 * f.gg + 3 * f.sp + 2) (10 + lg f.nu) (psum (2 ^ 2) fun i => eqb t.reverse i • M i) >>= fun c => let a := f.tailCl 0 (eqt t) r.1 c.1 y.1
  pure (((⟨f.uK [] a, fun u => g a.ls 1 * pK (f.pubs S a.rl) u, f.wKT c.1 y.1⟩, c.1), c.2), []))
def batchT (k : ℕ) (CL : ℕ → PV) (P : ℕ → ClT) : G (((LV → Tm) × Tm) × List PV) := f.ch 3 >>= fun mu => let p := pw mu 6; f.pq sw k 11 (psum 6 fun c => g p c • CL c) >>= fun r => rcv 6 >>= fun a =>
  let U := (R 6).map fun i => (P i).U r.1; let B := (R 6).map fun i => (P i).pb r.1
  gres (r.2 + psum 6 fun i => g p i • g U i • (pM sw (k + 22) a i + pc (g B i))) <| f.ch 3 >>= fun nu => let p := pw nu 6; rcv 32 >>= fun m =>
  gres (psum 6 (fun i => g p i • pM sw (k + 22) a i) + pc (sum ((R 32).map fun c => eqb (pick 0 r.1 [10, 9, 8, 4, 3]) c * g m c))) <| raw (0 + f.X) 32 >>= fun sg =>
  pure ((fun u => sum ((R 32).map fun j => g sg j * (sum ((R 6).map fun k => fr (g p k) j * (P k).w j (u.drop 6)) * eeT j (pick 0 r.1 [7, 6, 5, 2, 1, 0]) (u.take 6))), f.v0 m sg), [])
def foldT (q : Lv) (k : ℕ) (P : List LV × LV × LV) (v : Tm) (rs : List PV) : G (LV × PV × LV × Tm × LV) :=
  rep (fun i (s : LV × PV × LV) => rcv (if i = 0 then 2 else 2 + q.np) >>= fun m => f.ch q.gf >>= fun r => let M := pM sw (k + 2 * i) m
    pure (s.1 ++ [r], M 0 + r • (s.2.1 + M 1 + r • M 1), (R q.np).map fun j => dot [(r + g (P.1.getD j []) i, if i = 0 then g P.2.2 j else g m (2 + j))] (g s.2.2 j))) 7 0 ([], pc v, P.2.1) >>= fun s =>
  f.ch 2 >>= fun be => rcv (2 + q.np) >>= fun m => f.ch q.gf >>= fun z => let p := (pw be 4).tail
  pure (s.1, psum 3 (fun i => g p i • rs.getD i (pc 0)) + s.2.1, m, z, (R q.np).map fun j => dot [(z + g (P.1.getD j []) (f.LN + 16), g m (2 + j))] (g s.2.2 j))
variable (D : Pads) (c12 lb : ℕ)
def midM (S : LV) : G (((LV → Tm) × Tm) × List PV) := let sw := fun i => brev f.sp (D.lw i); let sp := fun i j => brev f.sp (D.lp i j); let sq := fun i => 256 * bmT f + i; let s := S.toArray
  (raw (5 + f.X) (9 + f.NT + 13) >>= fun t => f.layersT sw sp 3 t (pc 0)) >>= fun l => raw (f.gg + lb + f.X) 2 >>= fun c =>
  f.treeT sw sp (ktT f lb) (kpT f lb) (f.gg + lb) [] (pc (prT (fun i => dot [(g c 1, s.getD (2 * i + 1) 0)] (g c 0 + s.getD (2 * i) 0)) (f.gg + lb) 0)) >>= fun t => rcv 4 >>= fun u =>
  raw (lg (f.gg + nrT f lb) + f.X) (f.sp + f.gg + 1) >>= fun d => let r := (l.2 ++ t.2).length; let p := (pw (g d (f.sp + f.gg)) (r + 5 + 1)).tail
  let F := psum (r + 5) fun i => g p i • if i < r then (l.2 ++ t.2).getD i (pc 0) else if i < r + 4 then (l.1 (i - r)).2 else t.1.2 + pc (g c 0)
  gbR (f.postT sq S (sl d f.sp f.gg) (t.1.1.take f.gg) ({ f with cls := fun s => if s = 12 then c12 else f.cls s }.omega d)
    (fun rho => eqp (List.replicate (f.sp - 1 - lb) 0 ++ t.1.1.drop f.gg) rho * dot [(g rho (f.sp - 1), g c 1 + 1)] 1) (dual F) (g p (r + 4))
    (pc (pz F) + psum (r + 5) fun i => g p i • if i < r then pc 0 else if i < r + 4 then pM sq 0 u (i - r) else pc 0)) fun y =>
  f.batchT sq (26 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) (fun i => if i = 0 then y.2 else if i = 1 then pc 0 else pM sq 0 u (i - 2))
    fun i => if i = 0 then y.1.1 else if i = 1 then ⟨fun _ => 0, fun _ => 0, f.w1T y.1.2⟩ else (l.1 (i - 2)).1
/-- nw words a column, xT = its value at the eight folds -/
def runMT (q : Lv) (nw : ℕ) (xT : LV → Tm → LV → Tm) : G (Tm × LV × LV) := { f with LN := f.LN + 1 }.pins 0 0 q >>= fun P => new f.ns (.stm 1 · f.ns) >>= fun S => say (.lag 14) >>= fun _ =>
  f.midM D c12 lb S >>= fun b => f.foldT (fun i => 256 * bmT f + i) q (54 + 3 * f.gg + 3 * f.sp + 2 * lg f.nu) P b.1.2 b.2 >>= fun x => f.pins 1 x.1.length (f.lv.getD 1 q) >>= fun P' =>
  raw q.gq (q.t + (q.t + 3) / 4 + q.np) >>= fun o => new (nw * q.t) (.opn 0 nw ((qsT q o).map bitM)) >>= fun w =>
  (f.levels f.lv.tail 1 P' x.1 (ip ((R q.t).map fun i => xT x.1 x.2.2.2.1 (sl w (nw * i) nw)) o (ip (o.drop (q.t + (q.t + 3) / 4)) x.2.2.2.2 (Fmt.quad (pz x.2.1) x.2.2.1 x.2.2.2.1))) >>=
    f.tl (f.wts q 7 P.1 o) fun GV => [(x.2.2.2.1 + 1, b.1.1 GV), (x.2.2.2.1, dual x.2.1 (GV.drop 7))]) >>= fun z => pure (x.2.2.2.1, z)
def refMT (cs : Bool) : List Ins := let q := f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩
  ((if cs then rcv 37 >>= fun KY => f.runMT D c12 lb q 38 (f.xM KY) else f.runMT D c12 lb q 33 f.xU) 0).2.2
/-- pair j at po + 3j, 3j + 1, its product at 3j + 2; single pads from po + 84 -/
def padsT (po : ℕ) : Pads := let A := [3, 2, 1, 0].map fun l => klp f l + 2 * (9 + f.NT + 13)
  let lw := fun i => po + if 4096 ≤ i then 3 * (4 + (i - 4096) / 2) + i % 2 else match A.findIdx? fun a => a = i ∨ a + 1 = i with | some j => 3 * j + (i - A.getD j 0) | none => 84 + i - 2 * A.countP (· < i)
  ⟨lw, fun i _ => lw i + 2, fun _ => 0, 0, []⟩
end Fmt
end TowerProofs.ReferenceVerifier
