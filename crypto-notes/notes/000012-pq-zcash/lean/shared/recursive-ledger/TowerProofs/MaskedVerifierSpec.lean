import TowerProofs.LaneVerifierSpec
/-! The verifier for masked formats (plain layers, g = 0, one lane; cs = sealed columns). A value is a public term and the two readings of its pad part:
a at the x-slot weights u1 (pads of the lane), b at the weights u2 (pads of the row P). -/
namespace TowerProofs.ReferenceVerifier
open Fmt
structure M where
  (p a b : Tm)
  h : Bool
  /-- x-slot of a pad -/
  s : Nat := 0
instance : Coe Tm M := ⟨fun p => ⟨p, 0, 0, false, 0⟩⟩
instance : Add M := ⟨fun x y => ⟨x.p + y.p, x.a + y.a, x.b + y.b, x.h || y.h, 0⟩⟩
/-- x-slots (some (i, j) = product of the pads in slots i, j), row pads used, residuals -/
abbrev GM := StateT (Array (Option (Nat × Nat)) × Nat × List M) G
structure Mk where
  f : Fmt
  (cs : Bool) (po : Nat) (u1 u2 : Array Tm)
namespace Mk
variable (k : Mk)
def z : M := (0 : Tm)
def gm (l : List M) (i : Nat) : M := l.getD i z
def slot (t : Option (Nat × Nat)) : GM (Tm × Nat) := modifyGet fun s => ((k.u1.getD s.1.size 0, s.1.size), s.1.push t, s.2)
def rv (pl n : Nat) : GM (List M) := do (← (rcv n : G _)).mapM fun x => if pl = 1 then (fun y => ⟨x, y.1, 0, true, y.2⟩) <$> k.slot none else modifyGet fun s => (⟨x, 0, k.u2.getD s.2.1 0, true, 0⟩, s.1, s.2.1 + 1, s.2.2)
def dt (p : List (M × M)) (c : M := z) : GM M := do
  let d ← (p.filter fun x => x.1.h && x.2.h).mapM fun x => (·.1) <$> k.slot (some (x.1.s, x.2.s)); let t := p.flatMap fun x => (if x.1.h then [(x.2.p, x.1)] else []) ++ if x.2.h then [(x.1.p, x.2)] else []
  pure ⟨dot (p.map fun x => (x.1.p, x.2.p)) c.p, dot (t.map fun x => (x.1, x.2.a)) (c.a + sum d), dot (t.map fun x => (x.1, x.2.b)) c.b, c.h || !t.isEmpty, 0⟩
def az (p : List (M × M)) (c : M) : GM Unit := do let x ← k.dt p c; modify fun s => (s.1, s.2.1, s.2.2 ++ [x])
def rpd (pl : Nat) (x : M) : GM M := do let u ← k.rv pl 1; k.az [] (gm u 0 + x); pure (gm u 0)
def ipm (a : LV) (b : List M) (c : M := z) : GM M := k.dt ((a.map fun x : Tm => (x : M)).zip b) c
def res (v : M) : GM M := do let r := (← get).2.2; let b := pw (← k.f.ch (lg r.length)) (r.length + 1); modify fun s => (s.1, s.2.1, []); k.ipm b.tail r v
def quad (v : M) (m : List M) (r : Tm) : GM M := k.dt [(r, v + gm m 1), (fr r 1, gm m 1)] (gm m 0)
def rounds (pl n : Nat) (v : M) : GM (LV × M) := (R n).foldlM (fun s _ => do let m ← k.rv pl 2; let r ← k.f.ch 1; pure (s.1 ++ [r], ← k.quad s.2 m r)) ([], v)
def plain : Nat → LV → M → GM (List (Cl × M))
  | 0, _, _ => pure []
  | l + 1, c, v => do
    let f := k.f; let NT := lg f.neu; let NI := 9 + NT
    let s ← (R (NI + 13)).foldlM (fun s i => do let m ← k.rv 1 2; let x ← f.ch 1; pure (s.1 ++ [x], ← k.dt [(g c i, gm m 0 + gm m 1), (x, gm m 0), (fr x 1, gm m 1)] s.2)) ([], v)
    let m ← k.rv 1 3; k.az [(gm m 0, gm m 1)] (gm m 2 + s.2); let al ← f.ch 2; let rho := s.1
    let F := fun a b => [eqt (sl rho (NI + 7) 6), [1], eqt (sl rho NI 7), a, b, pw al 4, [1], [1]]; let eu := eqt (sl rho 3 NT) f.neu; let lo := sl rho (3 + NT) 6
    let v := (← k.dt [(al, gm m 0), (fr al 1, gm m 1)] (gm m 2)) + (tabT (7 + l) (F [1] (f.cfv l eu (eqt lo))) : M)
    let e := fun v => do let s ← k.rounds 1 (if l % 3 = 0 then 2 else 0) v; pure ((⟨0, F [] [], [], [g s.1 0, g s.1 1], eu, lo ++ rho.take 3⟩ : Cl), s.2)
    if l = 0 then (fun c => [c]) <$> e v else do
      let vw ← k.rv 1 1; let q ← k.rounds 1 13 (gm vw 0); let wv ← k.rv 1 1; k.az [(tabT (3 + l) (F (eqt (q.1.drop 7)) (eqt (q.1.take 7))), gm wv 0)] q.2
      let c ← e (v + gm vw 0); (· ++ [c]) <$> plain l (rho.take NI ++ q.1) (gm wv 0)
/-- returns the slot point and all coins of the PCS -/
def run : GM (LV × LV) := do
  let f := k.f; let n := f.sp; let nc := f.clm.length; let nf := f.fac.length; let q := f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩; let NT := f.LN + 16
  let KY ← (if k.cs then do let y ← rcv 37; say (.lag 3); pure y else pure [] : G LV)
  let P ← { f with LN := f.LN + 1 }.pins 0 0 q; let S ← new f.ns (.stm 1 · f.ns); say (.lag 14); let L ← k.plain 4 (← f.coins 5 (22 + lg f.neu)) z
  let r0 ← f.coins 4 (lg nc); let V0 ← k.rv 1 1
  let p ← [2, 1, 0, 5, 4, 3, 7, 6].foldlM (fun s j => do let r ← k.rounds 1 (f.gb j) s.2; pure (s.1.set j r.1, r.2)) (List.replicate 8 [] ++ [r0], gm V0 0)
  let c ← f.coins 5 (n + 1); let kp := g c n; let v ← k.dt [(kp, gm V0 0)] p.2; let fm ← k.rv 1 (nf + 2); let pt := p.1; let wc := eqt r0 nc
  let Z := pt.map fun l => l.foldl (fun z x => g z 0 * (x + 1) :: z) [1]; let F := (pt.take 8).map fun l => eqt l; let T := (R 48).map (tabT · F); let o := [0, 2, 5, 1, 3, 4, 6, 7]
  let gr ← ((f.clm.map (·.2)).eraseDups.mergeSort fun a b => key a ≤ key b).foldlM (fun (s : List (M × M) × List (List Nat × M)) t => do
    let ks := o.filterMap (t.getD · none)
    let y ← (List.range' 2 (ks.length - 1)).foldlM (fun (y : M × List (List Nat × M)) i => match y.2.lookup (ks.take i) with
      | some x => pure (x, y.2)
      | none => do let x ← k.dt [(y.1, gm fm (ks.getD (i - 1) 0))]; let x ← (if i < ks.length then k.rpd 1 x else pure x); pure (x, (ks.take i, x) :: y.2)) (gm fm (ks.headD 0), s.2)
    pure (s.1 ++ [(↑(prod (dot (f.clm.zipIdx.filterMap fun (u, i) => if u.2 = t then some (g wc i, g T u.1) else none)) (o.filterMap fun i => if t.getD i none = none then some (g (Z.getD i []) 0) else none)), y.1)], y.2)) ([], [])
  k.az ((kp, gm fm nf) :: (fr kp 1, gm fm (nf + 1)) :: gr.1) v; let bp := pw (← f.ch (lg (nf + 1))) (nf + 2); let v ← k.ipm bp.tail fm (gm fm (nf + 1))
  let CL ← L.mapM fun x => k.rpd 2 x.2; let v ← k.res v
  let s ← (R n).foldlM (fun s _ => do let m ← k.rv 2 3; let r ← f.ch 2; pure (s.1 ++ [r], ← k.dt [(r, s.2 + gm m 1 + gm m 2), (fr r 1, ← k.dt [(r, gm m 2)] (gm m 1))] (gm m 0))) ([], v)
  let rho := s.1; let m0 ← rcv 2; let m := m0.map (fun x : Tm => (x : M)) ++ (← k.rv 2 2); let Q := pt.map fun l => (l.reverse.zip rho.reverse).scanl (fun q x => q * (x.2 + x.1 + 1)) (1 : Tm)
  let kv := dot ((f.fac ++ [(8, f.voff, nc)]).zipIdx.map fun ((u : Nat × Nat × Nat), m) => let j := lg u.2.2
    (g bp (m + 1) * prod 1 ((R (n - j)).map fun i => if u.2.1.testBit (n - 1 - i) then g rho i else g rho i + 1), g (Q.getD u.1 []) j * g (Z.getD u.1 []) j))
  k.az [(f.omega c rho, ← k.dt [(gm m 0, gm m 1)] (gm m 2)), (dot [(g (eqt (rho.take (n - 11)) (k.po / 2048 + 1)) (k.po / 2048), v.a)] kv, gm m 3)] s.2
  let sg := eqt (← f.coins 1 2); let r ← k.rounds 2 (10 + lg f.nu) (← k.ipm sg m); let rc := r.1; let eu := eqt (sl rc 9 (lg f.nu)) f.nu; let e6 := eqt (rc.take 6); let rs := g rc (9 + lg f.nu); let e := eqt (sl rc 6 3)
  let e7 := (R (8 * f.nu - 7)).map fun i => g eu (i / 8) * g e (i % 8); let TP := (R (2 * f.C + f.H)).map fun u => g eu (u / 2) * (if u % 2 = 0 then rs + 1 else rs); let PB := f.pubs S []
  let p := pw (← f.ch 3) 6; let b ← k.rounds 2 11 (← k.ipm p (r.2 :: z :: CL)); let y ← k.rv 2 6; let e5 := eqt (b.1.take 5); let b6 := eqt (b.1.drop 5); let X := fun (s : LV) => s.flatMap fun x => e5.map (x * ·)
  k.az ((↑(g p 0 * tabT f.tab [eqt (sl rho (n - 6) 6), eqt (sl rho (n - 12) 6), eqt (rho.take (n - 12)) ((f.pns + 4095) / 4096), b6, X (eqt [rs]), sg, e6, e7]),
      ← k.dt [(↑(g e7 (8 * f.nu - 8) * g e6 0 * (rs + 1)), ↑(dot ((R ((PB.length + 63) / 64)).map fun j => (g e5 j, ip (sl PB (64 * j) 64) b6))))] (gm y 0)) ::
    L.zipIdx.map fun (c, l) => (↑(g p (l + 2) * tabT l ((c.1.F.set 3 b6).set 4 (X (if l % 3 = 0 then eqt c.1.ls else [1])))), gm y (l + 2))) b.2
  let NK := pw (← f.ch 3) 6; let s32 ← rcv 32; k.az [] ((ip (eqt ([3, 4, 8, 9, 10].map (g b.1))) s32 : M) + (← k.ipm NK y)); let si ← f.coins 0 32
  let s ← (R (q.fb + 6)).foldlM (fun s i => do
    let c ← k.rv 2 2; let d ← (if i = 0 then pure P.2.2 else rcv q.np : G LV); let r ← f.ch q.gf
    pure (s.1 ++ [r], ← k.quad s.2.1 c r, (R q.np).map fun j => dot [(r + g (P.1.getD j []) i, g d j)] (g s.2.2 j))) ([], ↑(dot (si.zipIdx.map fun (s, j) => (s, sum (s32.zipIdx.map fun (x, i) => .sc (f.TF i) (fr x j))))), P.2.1)
  let v ← k.res s.2.1; let c ← rcv 2; let d ← rcv q.np; let Zm ← f.ch q.gf; let AL := (R q.np).map fun j => dot [(Zm + g (P.1.getD j []) NT, g d j)] (g s.2.2 j); let r0 := s.1.length
  let P' ← f.pins 1 r0 (f.lv.getD 1 q); let t := q.t; let dp := q.lk + lg q.nco; let nw := if k.cs then 38 else 33; let o ← raw q.gq (t + (t + 3) / 4 + q.np); let e := eql s.1; let PC := o.drop (t + (t + 3) / 4)
  let qs := ((R 11).reverse.flatMap fun gi => if t.testBit gi then (R (2 ^ gi)).map (·, dp - gi) else []).zipIdx.map fun (x, i) => (x.1, x.2, g o (t + i / 4), 32 * (i % 4))
  let w ← new (nw * t) (.opn 0 nw (qs.map fun x => (x.1, (R x.2.1).map fun j => .view (mat fun i => if i = x.2.2.2 + j then 1 else 0) x.2.2.1)))
  let ms := (R 16).map fun j => mat fun i => if i / 8 % 8 = j % 8 then f.TF (j / 8 * 16 + i / 64 * 8 + i % 8) else 0
  let xs := (R t).map fun i => let c := sl w (nw * i) nw; let c := if k.cs then (R 33).map fun j => ip (KY.drop j) (c.drop 33) (g c j) else c; let a := fun j i => Tm.view (ms.getD j #[]) (g c i)
    let x := ip ((R 128).map fun j => a (j % 8) (j / 8 * 2) + a (8 + j % 8) (j / 8 * 2 + 1)) e; dot [(Zm, x + g c 32)] x
  let u ← f.levels f.lv.tail 1 P' s.1 (ip xs o (ip PC AL (Fmt.quad v.p c Zm))); let j := NT - u.1.length; let r ← f.rounds j u.2.1; let GV := u.1 ++ r.1; let lo := min j 5
  let RS := GV.drop 6; let ic := [1, 2, 3, 0, 4, 5, 6, 7, 8].map (g RS); let es := eql (sl RS 9 2); let T0 := eql (sl RS 11 (f.LN - 1)) ((f.nU + 3) / 4); let em := g T0 ((f.nU - 1) / 4) * g es ((f.nU - 1) % 4)
  let ET := (R (2 * f.C + f.H)).map fun u => let u := if u < 2 * f.C then 4 * (u / 2) + u % 2 else 4 * f.neu + u - 2 * f.C; g T0 (u / 4 + 1) * g es (u % 4); let mw := g NK 1 * g rc 0 * g rc 1; let mc := em * g ic 7 * g ic 8
  let cj := dot ((R 32).map fun j => let m := fun (x : Tm) (a b : LV) => prod x ((a.reverse.zip b).map fun y => fr y.1 j + y.2 + 1); let x := m 1 (sl rc 2 7) ic
    (m (g si j) ([0, 1, 2, 5, 6, 7].map (g b.1)) GV, dot ((x, fr mw j * mc) :: (m x (rc.take 2) (ic.drop 7), ip TP ET 0 j) :: L.zipIdx.map fun (c, l) => (m (m (fr (g NK (l + 2)) j) c.1.ls (RS.drop 9)) c.1.lo ic, ip c.1.eu T0.tail 0 j))))
  let e := eql (r.1.take lo); let ef := eql (r.1.drop lo) ((f.mf + 31) / 2 ^ lo)
  ck [(dot ((qs.zip o).map (fun (x, b) => (prod 1 ((R (NT - r0)).reverse.map fun t => g GV (r0 + t) * (.con (f.om (x.1 * 2 ^ x.2.1 / 2 ^ t) + 1) +
        .view (mat fun i => if x.2.2.2 + t ≤ i ∧ i < x.2.2.2 + x.2.1 then f.CB (i - x.2.2.2 - t) else 0) x.2.2.1) + 1), b)) ++
      (P.1.zip PC).map (fun (h, c) => (prod 1 ((List.range' r0 (NT - r0)).map fun j => g GV j + g h j + 1), c)) ++ u.2.2.2 GV ++ [(Zm + 1, cj), (Zm * em, v.b)]), ip ef ((R ef.length).map fun i => ip (sl u.2.2.1 (i * 2 ^ lo) (2 ^ lo)) e))] r.2
  pure (rho, GV)
end Mk
/-- a first pass gives the variables and counts that the weights need -/
def refM (f : Fmt) (cs : Bool) (po : Nat) : List Ins := let a := (Mk.run ⟨f, cs, po, #[], #[]⟩ (#[], 0, []) 0).1
  (Mk.run ⟨f, cs, po, (eqt (a.1.1.drop (f.sp - 11)) a.2.1.size).toArray, (eql (sl a.1.2 7 8) a.2.2.1).toArray⟩ (#[], 0, []) 0).2.2
/-- what the masked program must hold in its x-slots from po -/
def padsM (f : Fmt) (cs : Bool) : Array (Option (Nat × Nat)) := (Mk.run ⟨f, cs, 0, #[], #[]⟩ (#[], 0, []) 0).1.2.1
end TowerProofs.ReferenceVerifier
