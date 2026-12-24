import TowerProofs.ReferenceInstructions
/-! The verifier for lanes without mask, as a generator: layers or plain layers, klane, tail, batch, pcs. It reads the format and the CHILD's lane program only. -/
namespace TowerProofs.ReferenceVerifier
structure Lv where (fb nco lk t gq gf np : Nat)
/-- CB = Cantor basis; v, th = the constants RV i, TH i of the layer steps; ct i = u32 word i of the call constants; clm = (table, factor numbers), fac = (group, offset, length); al = tables of the alternatives -/
structure Fmt where
  (gg X NE LN neu nU mf ns tab : Nat)
  pl : Bool
  lv : List Lv
  (CB v th : Nat → Q)
  (C H nu sp pns voff nm np : Nat)
  (cls gb ct : Nat → Nat)
  clm : List (Nat × List (Option Nat))
  fac : List (Nat × Nat × Nat)
  al : List (Nat × List Nat)
def lg (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1
def R (n : Nat) := List.range n
namespace Fmt
variable (f : Fmt)
def om (x : Nat) : Q := (R 32).foldl (fun s i => if x.testBit i then s + f.CB i else s) 0
def TF (i : Nat) : Q := f.CB (i % 8) * (if i.testBit 3 then f.CB 8 else 1) * if i.testBit 4 then f.CB 16 else 1
def coins (b n : Nat) : G LV := raw (b + f.X) n
def ch (b : Nat) : G Tm := (g · 0) <$> f.coins b 1
def quad (v : Tm) (m : LV) (r : Tm) : Tm := dot [(r, v + g m 1), (fr r 1, g m 1)] (g m 0)
def cub (v : Tm) (m : LV) (p : Tm) : Tm := dot [(p, v + g m 1 + g m 2), (fr p 1, dot [(p, g m 2)] (g m 1))] (g m 0)
def rounds (n : Nat) (v : Tm) : G (LV × Tm) := rep (fun _ s => do let m ← rcv 2; let r ← f.ch 1; pure (s.1 ++ [r], quad s.2 m r)) n 0 ([], v)
def cubs (n : Nat) (v : Tm) : G (LV × Tm) := rep (fun _ s => do let m ← rcv 3; let r ← f.ch 2; pure (s.1 ++ [r], cub s.2 m r)) n 0 ([], v)
/-- what a layer or a lane leaves for the end batching and the PCS -/
structure Cl where
  v : Tm
  F : List LV
  (rl ls eu lo : LV)
def cfv (l : Nat) (eu oo : LV) : LV := (R 128).map fun y => dot ((R f.C).map fun t => let w := (R 64).map fun k => (f.ct (8 * (128 * t + 2 * k + y / 32 % 2) + y / 64 * 4 + y % 4)).testBit (y % 32 / 4 * 4 + l)
  let n := decide (32 < w.count true); (g eu t, sum ((if n then [1] else []) ++ (oo.zip w).filterMap fun x => if x.2 != n then some x.1 else none)))
def fin (l : Nat) (v : Tm) (F : List LV) (rl eu lo : LV) : G Cl := do let s ← f.rounds (if l % 3 = 0 then 2 else 0) v; pure ⟨s.2, F, rl, [g s.1 0, g s.1 1], eu, lo⟩
def plain : Nat → LV → Tm → G (List Cl)
  | 0, _, _ => pure []
  | l + 1, c, v => do
    let NT := lg f.neu + f.gg; let NI := 9 + NT
    let s ← rep (fun i s => do let m ← rcv 2; let x ← f.ch 1; pure (s.1 ++ [x], dot [(g c i, g m 0 + g m 1), (x, g m 0), (fr x 1, g m 1)] s.2)) (NI + 13) 0 ([], v)
    let m ← rcv 3; ck [(g m 0, g m 1)] (g m 2 + s.2); let al ← f.ch 2; let rho := s.1
    let F := fun a b => [eqt (sl rho (NI + 7) 6), [1], eqt (sl rho NI 7), a, b, pw al 4, [1], [1]]; let eu := eqt (sl rho 3 (NT - f.gg)) f.neu; let lo := sl rho (3 + NT) 6
    let v := dot [(al, g m 0), (fr al 1, g m 1)] (g m 2) + tabT (7 + l) (F [1] (f.cfv l eu (eqt lo))); let e := fun v => f.fin l v (F [] []) (sl rho (3 + NT - f.gg) f.gg) eu (lo ++ rho.take 3)
    if l = 0 then (fun c => [c]) <$> e v else do
      let vw ← rcv 1; let q ← f.rounds 13 (g vw 0); let wv ← rcv 1; ck [(tabT (3 + l) (F (eqt (q.1.drop 7)) (eqt (q.1.take 7))), g wv 0)] q.2
      let c ← e (v + g vw 0); (· ++ [c]) <$> plain l (rho.take NI ++ q.1) (g wv 0)
def layers : Nat → (tau o q r : LV) → (t sx v : Tm) → G (List Cl)
  | 0, _, _, _, _, _, _, _ => pure []
  | l + 1, tau, o, q, r, t, sx, v => do
    let NE := f.NE; let y ← rcv 7; let gp := pw (← f.ch 3) 8; let c3 ← f.rounds 3 (ip gp (y ++ [fr v 7 + sum ((R 7).map fun j => fr (g y j) (7 - j))])); let b ← rcv 254; let gj := eqt c3.1
    let gt := (R 8).map fun j => g gj j * (g gp j * sum ((R 4).map fun i => .sc (f.th i) (fr (g tau i) j)))
    let i0 ← dv 1 (dot ((R 8).map fun j => (g gt j, fr (g o 0) j))); let b := ip gt ((R 8).map fun j => ip o.tail b 0 j) c3.2 * i0 :: b
    let z ← f.ch 8; let s := (R 7).foldl (fun s _ => s + fr s 1) z; say (.nz (fr s 1 + s)); let L := (R 256).map fun d => Tm.div s (z + .con (f.om d))
    let c ← f.cubs (NE + 13) ((s + 1) * ip L (b ++ [sum b])); let rho := c.1
    let gj := (R 8).map fun j => prod (g gj j) (rho.zipIdx.map fun (u, i) => if i < NE + 6 then fr (if i < NE then g r i else g q (i - NE)) j + u + 1 else u * fr (if i = NE + 6 then sx else fr t (NE + 12 - i)) j + u + 1)
    let m ← rcv 3; ck [(sum gj, dot [(g m 0, g m 1)] (g m 2))] c.2; let al ← f.ch 2
    let F := fun a b => [eqt (sl rho (NE + 7) 6), [1], eqt (sl rho NE 7), a, b, pw al 4, [1], [1]]; let o := L.take 128; let re := sl rho (NE - 4) 4 ++ rho.take (NE - 4); let eu := eqt (re.take (NE - f.gg)) f.neu
    let v := dot [(al, g m 0), (fr al 1, g m 1)] (g m 2) + tabT (7 + l) (F [1] (f.cfv l eu ((R 64).map fun k => g o (2 * k) + g o (2 * k + 1)))); let e := fun v => f.fin l v (F [] []) (re.drop (NE - f.gg)) eu o
    if l = 0 then (fun c => [c]) <$> e v else do
      let vw ← rcv 1; let q ← f.rounds 7 (g vw 0); let b ← rcv 64; ck [] (q.2 + tabT (3 + l) (F b (eqt q.1))); let c ← e (v + g vw 0)
      let x ← dv 1 (g q.1 6 + 1); let t ← f.ch 6; let tp := pw t 8
      (· ++ [c]) <$> layers l ((R 4).map fun i => .con (f.v i)) o q.1 (rho.take NE) t (g q.1 6 * x) (x * ip tp ((R 8).map fun i => ip tp (sl b (8 * i) 8)) 0 3)
def omega (nu rho : LV) : Tm := let n := f.sp; let t1 := (R n).map fun k => g nu (n - 1 - k) * g rho (n - 1 - k); let E := (R n).map fun k => g nu (n - 1 - k) + g rho (n - 1 - k) + 1
  sum ((R 13).flatMap fun s => let b0 := f.cls s; let b1 := if s = 0 then f.pns else f.cls (s - 1); if b0 = b1 then [] else
    let x := (List.range' s (n - s)).foldl (fun (x : Tm × Tm × Tm) k => let u := fun (b : Nat) q => if b.testBit k then dot [(g E k + g t1 k, x.1), (g t1 k, q)] else (g E k + g t1 k) * q
      (if b1 / 2 ^ (k + 1) ≠ 0 then x.1 * g E k else x.1, u b0 x.2.1, u b1 x.2.2)) (1, 0, 0); [x.2.1, if b1 / 2 ^ n ≠ 0 then x.1 else x.2.2])
/-- ls = [rs, PW], eu = TP, lo = IC -/
def tail (v : Tm) (nu rp : LV) (kap : LV → Tm) : G Cl := do
  let n := f.sp; let c ← f.cubs n v; let rho := c.1; let m ← rcv 4; ck [(f.omega nu rho, dot [(g m 0, g m 1)] (g m 2)), (kap rho, g m 3)] c.2
  let s := eqt (← f.coins 1 2); let r ← f.rounds (10 + lg f.nu) (ip s m); let rc := r.1; let eu := eqt (sl rc 9 (lg f.nu)) f.nu; let e6 := eqt (rc.take 6); let rs := g rc (9 + lg f.nu); let e := eqt (sl rc 6 3)
  let e7 := (R (8 * f.nu - 7)).map fun i => g eu (i / 8) * g e (i % 8)
  pure ⟨r.2, [eqt (sl rho (n - 6) 6), eqt (sl rho (n - 12) 6), eqt (rho.take (n - 12)) ((f.pns + 4095) / 4096), [], [], s, e6, e7], rp, [rs, g e7 (8 * f.nu - 8) * g e6 0 * (rs + 1)],
    (R (2 * f.C + f.H)).map fun u => g eu (u / 2) * (if u % 2 = 0 then rs + 1 else rs), rc.take 9⟩
def crs (dg b : Nat) (r0 : LV) (v : Tm) : G (LV × Tm) := rep (fun i s => do let q ← rcv dg; let x ← f.ch b; pure (s.1 ++ [x], dot ((g r0 i, sum q) :: (pw x (dg + 1)).tail.zip q) s.2)) f.gg 0 ([], v)
def key (k : List (Option Nat)) : List Nat := k.map (·.getD (2 ^ 32))
def klane (sb : LV) : G Cl := let n := f.sp; let nc := f.clm.length; let nf := f.fac.length
  if nc = 0 then do let c ← f.coins 5 (n + f.gg); let r ← f.crs 2 1 (c.drop n) 0; f.tail r.2 c r.1 fun _ => 0 else do
  let r0 ← f.coins 4 (f.gg + lg nc); let V0 ← rcv 1
  let p ← rep (fun i s => do let k := [2, 1, 0, 5, 4, 3, 7, 6].getD i 0; let r ← f.rounds (f.gb k) s.2; pure (s.1.set k r.1, r.2)) 8 0 (List.replicate 8 [] ++ [r0.drop f.gg], g V0 0)
  let c ← f.coins 5 (n + 1); let kp := g c n; let r ← f.crs 8 3 r0 (dot [(kp, g V0 0)] p.2); let fm ← rcv (nf + 2); let pt := p.1; let wc := eqt (r0.drop f.gg) nc
  let Z := pt.map fun l => l.foldl (fun z x => g z 0 * (x + 1) :: z) [1]; let F := (pt.take 8).map fun l => eqt l; let T := (R 48).map (tabT · F)
  let gr := ((f.clm.map (·.2)).eraseDups.mergeSort fun a b => key a ≤ key b).map fun k => let o := [0, 2, 5, 1, 3, 4, 6, 7]; let y := (o.filterMap (k.getD · none)).map (g fm)
    (prod (dot (f.clm.zipIdx.filterMap fun (q, i) => if q.2 = k then some (g wc i, dot (f.al.zipIdx.map fun (a, j) => (g sb j, g T q.1 + g T (a.2.getD i 0))) (g T q.1)) else none))
      (o.filterMap fun i => if k.getD i none = none then some (g (Z.getD i []) 0) else none), prod (g y 0) y.tail)
  ck ((kp, g fm nf) :: (fr kp 1, g fm (nf + 1)) :: gr) r.2; let bp := pw (← f.ch (lg (nf + 1))) (nf + 2)
  f.tail (ip bp.tail fm (g fm (nf + 1))) c r.1 fun rho => let Q := pt.map fun l => (l.reverse.zip rho.reverse).scanl (fun q x => q * (x.2 + x.1 + 1)) (1 : Tm)
    dot ((f.fac ++ [(8, f.voff, nc)]).zipIdx.map fun ((q : Nat × Nat × Nat), m) => let k := lg q.2.2
      (g bp (m + 1) * prod 1 ((R (n - k)).map fun i => if q.2.1.testBit (n - 1 - i) then g rho i else g rho i + 1), g (Q.getD q.1 []) k * g (Z.getD q.1 []) k))
def pubs (S rp : LV) : LV := let lo := (rp.length + 1) / 2; let a := eqt (rp.take (rp.length - lo)); let b := eqt (rp.drop (rp.length - lo)); let s := S.toArray
  1 :: S.take f.nm ++ (R f.np).map fun k => ip a ((R a.length).map fun i => dot (b.zipIdx.map fun (y, j) => (y, s.getD (f.nm + (i * 2 ^ lo + j) * f.np + k) 0)))
def batch (sb PB : LV) (a : Cl) (L : List Cl) : G (LV × LV × LV) := do
  let p := pw (← f.ch 3) 5; let r ← f.rounds 11 (ip p ((a :: L).map (·.v))); let y ← rcv 5; let e5 := eqt (r.1.take 5); let e6 := eqt (r.1.drop 5)
  let F := fun (c : Cl) (s : LV) => (c.F.set 3 e6).set 4 (s.flatMap fun x => e5.map (x * ·)); let F0 := F a (eqt (a.ls.take 1))
  ck ((g p 0 * (if f.al = [] then tabT f.tab F0 else sum (f.al.zipIdx.map fun (t, j) => tabT t.1 (F0.set 5 ((a.F.getD 5 []).map (· * g sb j))))),
      dot [(g a.ls 1, dot ((R ((PB.length + 63) / 64)).map fun j => (g e5 j, ip (sl PB (64 * j) 64) e6)))] (g y 0)) ::
    L.zipIdx.map fun (c, l) => (g p (l + 1) * tabT l (F c (if l % 3 = 0 then eqt c.ls else [1])), g y (l + 1))) r.2
  let p := pw (← f.ch 3) 5; let s ← rcv 32; ck [] (ip (eqt ([3, 4, 8, 9, 10].map (g r.1))) s + ip p y); pure (p, [7, 6, 5, 2, 1, 0].map (g r.1), s)
/-- points (from variable g0), values, partials -/
def pins (l g0 : Nat) (q : Lv) : G (List LV × LV × LV) := do
  say .com; if q.np = 0 then pure ([], [], []) else do
  let n := f.LN + 16 - g0; let o ← f.coins q.gf (q.np * n); let a ← rcv q.np; let d ← rcv q.np
  pure ((R q.np).map fun p => let e := List.replicate g0 0 ++ sl o (p * n) n; if l = 0 then (e.set 15 (.con (f.om p))).set 16 (.con (f.om (p / 2))) else e, a, d)
/-- returns the coins, the claim, the clear vector and, as functions of all coins, the weight terms -/
def levels : List Lv → Nat → List LV × LV × LV → LV → Tm → G (LV × Tm × LV × (LV → List (Tm × Tm)))
  | [], _, P, GV, v => pure (GV, v, P.2.1, fun _ => [])
  | q :: rest, l, P, GV, v => do
    let fb := q.fb + if l = 0 then 6 else 0; let n := q.t; let dp := q.lk + lg q.nco; let nw := if l = 0 then 32 else 2 ^ fb; let NT := f.LN + 16
    let s ← rep (fun i s => do
      let c ← rcv 2; let d ← (if i = 0 then pure P.2.2 else rcv q.np); let r ← f.ch q.gf
      pure (s.1 ++ [r], quad s.2.1 c r, (R q.np).map fun j => dot [(r + g (P.1.getD j []) s.1.length, g d j)] (g s.2.2 j))) fb 0 (GV, v, P.2.1)
    let r0 := s.1.length; let P' ← match rest with | u :: _ => f.pins (l + 1) r0 u | [] => (fun d => ([], d, [])) <$> rcv f.mf
    let o ← raw q.gq (n + (n + 3) / 4 + q.np); let e := eql (s.1.drop (r0 - fb)); let PC := o.drop (n + (n + 3) / 4)
    let qs := ((R 11).reverse.flatMap fun gi => if n.testBit gi then (R (2 ^ gi)).map (·, dp - gi) else []).zipIdx.map fun (x, i) => (x.1, x.2, g o (n + i / 4), 32 * (i % 4))
    let bm := (Array.range 128).map fun j => mat fun i => if i = j then 1 else 0
    let w ← new (nw * n) (.opn (if l = 0 then 0 else l + 1) nw (qs.map fun x => (x.1, (R x.2.1).map fun k => .view (bm.getD (x.2.2.2 + k) #[]) x.2.2.1)))
    let ms := (R 16).map fun k => mat fun i => if l = 0 then (if i / 8 % 8 = k % 8 then f.TF (k / 8 * 16 + i / 64 * 8 + i % 8) else 0) else if i / 32 = k % 4 then f.TF (k / 4 * 8 + i % 8) * Q.of (2 ^ (i / 8 % 4)) else 0
    let xs := (R n).map fun i => let c := sl w (nw * i) nw; let a := fun k j => Tm.view (ms.getD k #[]) (g c j)
      ip (if l = 0 then (R 128).map fun k => a (k % 8) (k / 8 * 2) + a (8 + k % 8) (k / 8 * 2 + 1) else if fb = 4 then (R 16).map fun k => sum ((R 4).map fun t => a (4 * t + k % 4) (4 * t + k / 4)) else c) e
    let z ← levels rest (l + 1) P' s.1 (ip xs o (ip PC s.2.2 s.2.1))
    pure (z.1, z.2.1, z.2.2.1, fun GV => (qs.zip o).map (fun (x, b) => (prod 1 ((R (NT - r0)).reverse.map fun t => g GV (r0 + t) * (.con (f.om (x.1 * 2 ^ x.2.1 / 2 ^ t) + 1) +
        .view (mat fun i => if x.2.2.2 + t ≤ i ∧ i < x.2.2.2 + x.2.1 then f.CB (i - x.2.2.2 - t) else 0) x.2.2.1) + 1), b)) ++
      (P.1.zip PC).map (fun (h, c) => (prod 1 ((List.range' r0 (NT - r0)).map fun j => g GV j + g h j + 1), c)) ++ z.2.2.2 GV)
def conj (a : Cl) (L : List Cl) (NK XI sg GV : LV) : Tm := let RS := GV.drop 6; let ic := [1, 2, 3, 0, 4, 5, 6, 7, 8].map (g RS); let wl := eql (ic.take 2); let e := eql (ic.drop 2); let es := eql (sl RS (9 + f.gg) 2)
  let T0 := eql (sl RS (11 + f.gg) (f.LN - 1 - f.gg)) ((f.nU + 3) / 4); let ET := (R (2 * f.C + f.H)).map fun u => let u := if u < 2 * f.C then 4 * (u / 2) + u % 2 else 4 * f.neu + u - 2 * f.C; g T0 (u / 4) * g es (u % 4)
  dot ((R 32).map fun j => let m := fun (x : Tm) (a b : LV) => prod x ((a.reverse.zip b).map fun y => fr y.1 j + y.2 + 1); let cl := fun k (c : Cl) => m (fr (g NK k) j) c.rl (RS.drop 9)
    let y := L.zipIdx.map fun (c, l) => let x := m (cl (l + 1) c) c.ls (RS.drop (9 + f.gg)); let d := ip c.eu T0 0 j; if f.pl then (m x c.lo ic, d) else (x * d, ip c.lo e 0 j)
    (m (g sg j) XI.reverse GV, dot ((m (cl 0 a) a.lo ic, ip a.eu ET 0 j) :: if f.pl then y else [(dot y, sum ((R 4).map fun i => .sc (sq j (f.v i)) (g wl i)))])))
def pcs (P : List LV × LV × LV) (b : LV × LV × LV) (w : LV → LV → Tm) : G Unit := do
  let sg ← f.coins 0 32; let z ← f.levels f.lv 0 P [] (dot (sg.zipIdx.map fun (s, j) => (s, sum (b.2.2.zipIdx.map fun (x, i) => .sc (f.TF i) (fr x j)))))
  let k := f.LN + 16 - z.1.length; let r ← f.rounds k z.2.1; let GV := z.1 ++ r.1; let lo := min k 5; let e := eql (r.1.take lo); let es := eql (r.1.drop lo) ((f.mf + 31) / 2 ^ lo)
  ck [(dot (z.2.2.2 GV ++ [(1, w sg GV)]), ip es ((R es.length).map fun i => ip (sl z.2.2.1 (i * 2 ^ lo) (2 ^ lo)) e))] r.2
/-- variables 0, 1, 2.. are the format digest and the class bits of a universal verifier -/
def run : G LV := do
  let sb := vars 2 f.al.length; let P ← f.pins 0 0 (f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩); let S ← new f.ns (.stm 1 · f.ns); say (.lag 14)
  let L ← if f.pl then do f.plain 4 (← f.coins 5 (22 + lg f.neu + f.gg)) 0 else do
    let c ← f.coins 8 (17 + f.NE); f.layers 4 (eqt (c.take 2)) (eqt (sl c 2 7)) (sl c 9 7) (c.drop 17) (g c 16) (fr (g c 16) 6) 0
  let a ← f.klane sb; let b ← f.batch sb (f.pubs S a.rl) a L; f.pcs P b (f.conj a L b.1 b.2.1); pure S
def ref : List Ins := (f.run (if f.al = [] then 0 else 2 + f.al.length)).2.2
end Fmt
end TowerProofs.ReferenceVerifier
