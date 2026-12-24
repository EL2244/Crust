import ServiceChild.ChildVerifier
/-! The arithmetic of the child's verifier as pure functions of the words that the events name (formats with rho = mm = 0). -/
namespace CompiledCircuits.ServiceTables
open TowerField Leaf SignatureRow
/-- message, coin -/
abbrev Rn := List F × F
/-- path bits (lowest first), bits off the mask, column words -/
structure Qy where (b os u : List F)
/-- level l: coin of the next tops, words and coin before the queries, stratum words, queries, folding rounds after them -/
structure Lv where (zt : F) (w : List F) (gam : F) (s4 : List F) (q : List Qy) (rs : List Rn)
structure In where (sw a : List F) (p ip iq : F) (ti : List Rn) (ab : Rn) (ly : List (List Rn × List F)) (li : List Rn) (w : F) (u : List F) (s : Rn) (r0 : List Rn) (lv : List Lv)
def coins (l : List Rn) : List F := l.map (·.2)
def rndsT (r : List F) (l : List Rn) (v : F) : F := (r.zip l).foldl (fun v (r, h, x) => dt [x + r, x * x + r] h v) v
def srndT (l : List Rn) (c : F) : F := l.foldl (fun c (e, r) => ml r (ml r e[1]! c) e[0]!) c
def linT (l : List Rn) (v : F) : F := l.foldl (fun v (h, y) => ml y (ml y h[1]! (v + h[1]!)) h[0]!) v
def sqs (n : Nat) : F → List F := it n fun x => x * x
def nb (b : Bool) : F := if b then 1 else 0
def sq (l : List F) (b k : Nat) : List F := mats (eqf (sl l b k))
def kv (e : Nat × Nat) (x : F) : F := sk (.ofNat 64 e.2) ((e.1 % 3).repeat F.y x)
structure Ti where (x : List F) (c1 : F) (th : List F) (nx iv : F) (wl rI : List F) (v : F)
variable (S : Sh)
def tiesT (i : In) : Ti :=
  let LR := S.LR; let LJ := lgc S.J; let o := LR + LJ; let sw := i.sw; let r := sqs (o + 11) i.p; let th := 1 :: r.drop (o + 9); let x := coins i.ti; let y := x.drop (o + 6); let m := i.ab.1; let c1 := i.ab.2; let c2 := c1 * c1; let h1 : F := y[7]! * y[8]! + y[7]! + y[8]! + 1
  let v := rndsT (r.take o ++ R 6 (fun b => let x := p2 (2 ^ b); kF (cs (kmul x (inv (x ^^^ 1))))) ++ sl r o 9) i.ti (prod (pw2 1 (R S.MR (sw[11 + 6 * ·]!))) (r.drop o) (R 9 fun b => nb (!Nat.testBit 47 b)))
  let La := tens (sq y 2 2) (sq y 0 2); let Q := sq y 4 3; let TE := (fams S).flatten
  let cn := fun k j => dt (R 16 fun a => sumF (TE.filterMap fun e => if e.w < (0 : Int) ∧ (e.q, e.lam, e.ka / 3) = (k, a, j) then some (kv (e.ka, e.co) (1 :: sw)[Int.toNat (-1 - e.w)]!) else none)) La
  let u := x.zipWith (· * ·) (sqs o i.ip); let w := x.zipWith (fun (x q : F) => (x + 1) * q) (sqs o i.iq); let w0 := c2 * h1 * (y[6]! + Q[4]! + (1 : F))
  ⟨x, c1, th, dt ((w.zip x).scanl (fun (P : F) (w, x) => P * (w + x + 1)) 1) (u.zipWith (· + ·) x), prod 1 u w, [w0, w0.y, w0.y.y, w0 * th[1]!], y.take 2 ++ x.take 4 ++ sl x (4 + LJ) (LR - 4) ++ sl y 2 2 ++ sl x 4 LJ,
    dt [m[0]!, c2] [m[1]! + c1, ml h1 (dt Q (R 8 fun k => dt th.tail [cn k 1, cn k 2] (cn k 0))) m[1]!] v⟩
/-- coins, table, claim so far, products put off, copy rows -/
structure Ls where (r : List F) (f : Lf) (v : F) (t : List (F × F)) (z : List F)
def layT (wl : List F) (s : Ls) (l : Nat × List Rn × List F) : Ls :=
  let k := l.1; let n := s.r.length; let u := l.2.1.take n; let z := sl l.2.1 n 7; let h := l.2.1[n + 7]!.1; let x := l.2.1[n + 7]!.2; let a := l.2.1[n + 8]!.1; let c := l.2.1[n + 8]!.2; let o := l.2.2; let x2 := x * x; let yh := z[6]!.2
  let zl := eq8 ((sl z 3 3).map (·.2)); let zh := eq8 ((z.take 3).reverse.map (·.2)); let s8 := fun (a : List F) => a.zipIdx.map fun (a, i) => sF (fmul (IA (i.testBit 0)) (fmul (IA (i.testBit 1)) (IA (i.testBit 2)))) a
  let ey := R 5 fun y => let l := L3.getD (y % 3) (Y, Y, Y); let e := fun a b c => sF l.1 a + sF l.2.1 b + sF l.2.2 c; e yh (x * yh) (x2 * yh) + if y < 3 then e 1 x x2 else 0
  let p := ey.zipIdx.map fun (e, y) => sF (IA (3 ≤ y)) e; let pick := fun (l : List F) (g : Nat → Bool) => sumF (l.zipIdx.filterMap fun (a, j) => if g j then some a else none)
  let rc := dt [pick zl k.testBit, pick zh fun j => j ≠ 0 && k.testBit (8 * j + 7)] [zh[0]!, zl[7]!]
  let T := R 5 fun x => dt [a[(x + 1) % 5]!, if x = 0 then rc else 0] [a[(x + 2) % 5]!, ey[0]!] (a[x]! + a[(x + 2) % 5]!); let col := T.map (· * sumF p); let one := fun l : List F => (sumF l + 1) :: l
  let al := R 20 fun l => ml T[l % 5]! p[l / 5]! col[(l + 4) % 5]!; let al := al ++ R 5 fun x => col[x]! + col[(x + 4) % 5]! + sumF (R 4 (al[x + 5 * ·]!))
  let A := u.map (fun (h, c) => (c, ml c h[1]! h[0]!)) ++ z.map (fun (h, c) => (c, ml c (ml c h[2]! h[1]!) h[0]!)) ++ [(x, h[0]!), (x2, dt [x, x2] [h[2]!, dt [x, x2] (h.drop 4) h[3]!] h[1]!),
    (c, dt [c, c * c] [a[1]!, dt [c, c * c] (a.drop 3) a[2]!] a[0]!), (o[0]!, tab0 ⟨o[0]!, sl o 1 5, one (sl o 6 7), one (o.drop 13)⟩ al col (s8 zl) (s8 zh))]
  ⟨coins u, ⟨c, ey, zl, zh⟩, s.v + dt A.unzip.1 A.unzip.2 ((sumF (z.flatMap (·.1))).y + sumF h + h.foldr (fun a s => (a + s).y) 0),
    s.t ++ s.r.zip (u.map (sumF ·.1)) ++ (if s.t.isEmpty then [(dt (wl.map (· * p[0]!)) T, pw2 1 (s8 zl) * pw2 8 (s8 zh))] else []), s.z ++ o.zipWith (· + ·) (s.f.c :: s.f.ey ++ s.f.zl.tail ++ s.f.zh.tail)⟩
def layersT (t : Ti) (ly : List (List Rn × List F)) : Ls := let s := (RC.zip ly).foldl (layT t.wl) ⟨t.rI, ⟨0, [], [], []⟩, t.v, [], []⟩
  ⟨s.r.map mat, ⟨s.f.c, mats s.f.ey, mats s.f.zl, mats s.f.zh⟩, dt s.t.unzip.1 s.t.unzip.2 s.v, [], s.z⟩
/-- the table of weights at pt; values computed but not all used -/
def omT (t : Ti) (rI : List F) (lf : Lf) (pt : List F) : F × List F :=
  let LR := S.LR; let o := LR + lgc S.J; let xz := sl t.x o 6; let y := t.x.drop (o + 6); let c1 := t.c1; let c2 : F := c1 * c1; let hm : F := y[7]! * y[8]!; let h : F := hm + y[7]!; let h1 : F := h + y[8]! + 1; let th := t.th
  let el := sq y 0 2; let et := sq y 2 2; let La := tens et el; let Q := sq y 4 3; let TE := (fams S).flatten
  let zl := sq pt 0 3; let z2 := sq pt 3 2; let zh := tens (sq pt 5 1) z2; let ll := sq pt 6 2; let lh := sq pt 8 2; let T := tens (sq pt 12 3) (sq pt 10 2); let xl := mat (pw2 1 zl); let u0 := xz[5]!; let p0 := pt[5]!
  let ks := ((TE.filter (0 ≤ ·.w)).map fun e => (e.ka, e.co)).eraseDups; let tb := [[c1, c2, 0, t.nx, t.iv, u0 + 1, u0], Q, La ++ tens (eqf (sl rI (LR + 2) 2)) (eqf (rI.take 2)), ks.map fun e => kv e th[e.1 / 3]!, T, lh, ll, zl ++ [xl], zh ++ [p0 + 1, p0]]
  let pr := fun T => prts (fun s i => if i < 256 then tb[s]![i]! else pw2 8 (R 8 fun j => nb (i.testBit j) * zh[j]!)) 20 (srt T); let dp := fun n (p : List (F × F)) => dt p.unzip.1 p.unzip.2 0 n; let ev := fun T => fin (srt T) (pr T)
  let at' := fun (w : Nat) => [w / 16 + 1, w / 4 % 4 + 1, w % 4 + 1]; let lw := R 21 fun l => ev (R 15 fun a => [0, 0, 17 + a, 0] ++ at' (src a l) ++ [0, 0]); let cl := mats (R 5 fun x => sumF (R 5 fun y => lw.getD (x + 5 * y) 0))
  let fam := fun wd => (fams S).flatMap fun f => let T := f.filter fun e => 0 ≤ e.w ∧ (e.vw = 0 && e.j = 255) = wd; if T.isEmpty then [] else pr (T.map fun e =>
    [if e.t < 2 then e.t + 1 else if e.rf = 0 then 0 else 3 + e.rf, e.q + 1, e.lam + 1, ks.idxOf (e.ka, e.co) + 1] ++ at' e.w.toNat ++ if wd then [0, 0] else if e.vw = 1 then [e.j % 8 + 1, e.j / 8 + 1] else [9, 257 + e.j])
  let om := ml h1 (dp 0 (fam false ++ [(dp 0 (fam true), xl * pw2 8 zh)])) (lf.c * tab0 lf (R 25 fun l => lw.getD l 0 + cl[(l + 4) % 5]!) cl zl zh)
  -- bit rows: adders of the tag's call, borrows
  let a8 := sq xz 0 3; let a4 := sq xz 3 2; let k := y[1]!; let aq : F := c1 + 1; let aP : F := c2 + 1; let L0 := R 8 fun j => dt a8 (zl.drop j); let L1 := R 8 fun j => dt (a8.drop (8 - j)) zl; let H := R 4 fun j => dt a4 (z2.rotateLeft j)
  let e0 := a8[0]! * a4[0]!; let tp := e0 * zl[7]! * z2[3]!; let c0 := L0[0]! * H[0]!; let cS := dt [L0[7]!, L1[7]!] [H[3]!, H[0]!] tp
  let cq := R 32 fun j => let i := (j + 31) % 32; dt [L0[j % 8]!, L1[j % 8]!, aq * L0[i % 8]!, aq * L1[i % 8]!, aq * e0 * zl[i % 8]!] [H[j / 8]!, H[(j / 8 + 1) % 4]!, H[i / 8]!, H[(i / 8 + 1) % 4]!, z2[i / 8]!]
  let w0 := u0 * p0; let s1 := y[0]! + pt[6]!; let kk := k * pt[7]!; let eh : F := u0 + p0 + 1; let g0 : F := eh * (s1 + 1); let g1 := ml s1 (u0 + p0) (w0 + p0); let cg := [g0, g1, g0 + eh, g1 + u0 + p0]
  let T1 := R 8 fun j => dt (sl Q j (7 - j)) (T.drop 18); let T0 := R 8 fun j => ml Q[7]! T[25 - j]! T1[j]!
  let ch := R 2 fun d => dt et (R 4 fun e =>
    let y := R 5 fun s => dp e ((List.range (8 - min e 1)).filterMap fun D => if s = 4 ∨ D ≠ 0 ∨ s < e + d then let g := if d = 1 then [0, 16, 24, 40, 48] else [0, 12, 19, 31, 38]
      some ((if s = 4 then Q else if e = 0 then T0 else T1)[D]!, cq[(g[4]! * D + g[e + d]! + 64 - g[s % 4]!) % 32]!) else none)
    dt [cg[(1 + 2 * d) * (e / 2) % 4]!, cg[(1 + 2 * d) * (e / 2 + 3) % 4]!] [dt [y[0]!, y[1]!, y[4]!] [lh[0]!, lh[1]!, T[17]! * lh[2]!], dt (sl y 2 2) (lh.drop 2)])
  let ek : F := k + pt[7]! + 1; let q7 := Q[7]! * T[25]!; let hi := dt (et.drop 2) (lh.drop 2); let ss := g0 * ek * dt [T1[0]!, q7] [dt et lh, et[0]! * lh[0]!]; let em := sq y 1 2; let QM := sq y 3 3; let pm := sq pt 7 2; let eg := mats (eqf [u0, y[0]!])
  let SM := R 7 fun j => T[26 + j / 2]! * (pt[9]! + nb (j % 2 = 0)); let pa := (k + (1 : F)) * dt et pm * dt Q SM
  let pp := dt [g0, kk * (g0 + eh)] [ml (kk * T1[0]!) (dt [et[1]!, et[3]!] [lh[0]!, lh[2]!]) pa, dt [T1[0]! * et[2]!, dt (Q.take 7) (T.drop 17) * et[0]!] [lh[1]!, lh[3]!]]
  let sM := dt em pm * dt QM SM; let pM := (pt[7]! + (1 : F)) * dt [dt (QM.take 7) (T.drop 18), dt (QM.take 7) (T.drop 17)] [dt em.tail lh, em[0]! * lh[3]!]
  let mw := R 9 fun j => if j = 8 then T[16]! * lh[3]! * (ll[3]! * (p0 + (1 : F))) else let w := T[15]! * lh[0]! * ll[j / 2]!; if j % 2 = 1 then w * p0 else w + w * p0
  let ym := R 7 fun i => dp 0 ((msc i).map fun e => (em[e.2 / 8 * 2 + e.2 % 2]! * eg[e.2 / 2 % 4]!, mw[e.1]!)); let cu := ml (aq + c2) cS c0; let cp := ml aP cS c0
  let e2 : F := (s1 + 1) * ek; let ZE := c0 * eh * e2; let ZS := dt [e2 * eh, tp] [cS, dt [e2, dt el.tail ll] [u0 + w0, p0 + w0]]
  (dt [h, hm * (y[6]! + (1 : F))] [dt [pt[7]! + kk, k + kk, cu, cp] [ch[0]!, ch[1]!, ss, pp]
    (dt [q7 * hi, Q[7]! * T[15]! * ZE] [ml (c1 + c2) ZS ZE, dt [c1, aP] [dt (et.drop 2) [lh[1]!, lh[0]!], dt (et.drop 2) [lh[0]!, lh[2]!]]]), dt [g0, cq[0]!] [dt [cu, cp] [sM, pM], dt QM ym]] om, tb[2]![31]! :: cq)
def stT (d j : Nat) : F := cF ⟨om (j <<< d), .ofNat 64 (j <<< d), 0⟩
/-- points of the queries -/
def ptsT (d : Nat) (v : Lv) : List F := v.q.zipIdx.map fun (q, j) => let o := if j < v.q.length / 4 * 4 then stT d (j / 4 * 4) + v.s4[j % 4]! else stT d j
  mat (sumF (kF o.a :: (q.b.zipIdx ++ q.os.zipIdx).map fun (b, h) => sk CB[h]! b))
/-- the claim after level l; state: claim, weights of the rows -/
def lvT (r0 : List F) (s : F × List F) (x : Lv × Nat) : F × List F :=
  let v := x.1; let l := x.2; let n := v.q.length; let c := if l + 1 < S.lv.length then ml v.gam (trip v.w)[0]! s.1 else s.1; let p := sumd (pows n v.gam) (v.q.map fun q => dt s.2 (if l = 0 then q.u else trip q.u))
  (srndT v.rs (if l = 0 then ml (r0[0]! + kF (cs CB[32]!)) (p + bar (sumd (pows n (bar v.gam)) (v.q.map (dt (ten ml (r0.tail.map bar) (S.w 0)) ·.u)))) (c + p) else c + p), ten ml (coins v.rs).reverse (S.nr (l + 1)))
/-- norm, value, stratum, final -/
def opnT (i : In) (pt : List F) : List F :=
  let nb := 5 + lgc S.J; let x := (sl pt (10 + nb) S.LR).reverse ++ sl pt (5 + nb) 5 ++ sl pt 5 nb; let s := i.s.1; let sg := i.s.2; let lo := (eqf (pt.take 3) 1).map mat; let lv := i.lv.zipIdx; let d := fun l => S.lv[l]!.2.2.1
  let cf := fun (z o j : Nat) => (List.range 3).foldl (fun a b => if z.testBit b then kmul a (SignatureRow.sq (64 - j) CB[2 ^ (o + b)]!) else a) 1
  let md := R 32 fun i => mat (sumF (R 8 fun z => sk (cf z 0 (i % 8)) s[i / 8 * 8 + z]!))
  let r0 := (coins i.r0).reverse; let r := (coins (i.r0 ++ i.lv.flatMap (·.rs))).reverse
  let c := (lv.foldl (lvT S r0) (srndT i.r0 ((List.range 32).foldr (fun j c => dt [c, sumF (R 4 fun z => sk (cf z 3 j) md[8 * z + j % 8]!)] [c, sg]) 0), ten ml r0.tail (S.nr 0))).1
  let cj := it 32 (·.map fun e => e * e) ((i.u ++ [sg]).map mat); let J := S.lv.length - 1
  let A := lv.foldl (fun A (v, l) => let n := S.m l; let x := (ptsT (d l) v).map (sub n); A + sumd ((pows v.q.length v.gam).zipWith (prod · · (r.take (n - 1))) x) (x.map (·[n - 1]! + r[n - 1]!)))
    (sumF ((cut 8 cj).map fun g => dt (g.map fun y => prod y.getLast! y.tail r.tail) (g.map (·[0]! + r[0]!))) + sumF (lv.dropLast.map fun (v, l) => prod v.gam (it (S.m l) (fun x => ml x x x) v.zt) r))
  x.zipWith (fun x u => ml u (x + 1) x) i.u ++ [ml (dt (eqf (sl pt 3 2) 1) ((cut 8 s).map (dt lo ·))) (x.foldl (fun C x => C * (x + 1)) 1) i.w] ++ lv.flatMap (fun (v, l) => v.s4.zipIdx.map fun (s, k) => s + stT (d l) k) ++
    [ml (evt ((trip ((i.lv.map (·.w)).getLast!)).take (S.k J)) ((cut 3 (r.take (S.m J))).map (ten ml ·))) A c]
def zs (i : In) : List F := let t := tiesT S i; let l := layersT t i.ly; let pt := (coins i.li).reverse; let o := omT S t l.r l.f pt
  i.a.zipWith (· + ·) i.sw ++ [ml i.p i.ip 1, ml (i.p + 1) i.iq 1] ++ l.z ++ o.2.map (fun x => x + x) ++ ml o.1 i.w (linT i.li l.v) :: opnT S i (pt.take 10 ++ sl l.r (S.LR + 4) (lgc S.J) ++ pt.drop 10 ++ sl l.r 2 S.LR)
/-! The words of the events. -/
/-- a round: columns of its message, last step -/
def rounds : List IndexedVerifierText.Sp → List Nat → List (List Nat × IndexedVerifierText.Sp)
  | [], _ => []
  | s :: l, b => let b := b ++ List.range' (256 * s.b + 168) 8; if s.hi then (b, s) :: rounds l [] else rounds l b
def wF (c : Nat) : F := kF (vw c)
def coin (s : IndexedVerifierText.Sp) : F := pack (ws s.b 180 3)
def rn (n : Nat) (r : List Nat × IndexedVerifierText.Sp) : Rn := (trip ((r.1.take (3 * n)).map wF), coin r.2)
def bitsF : List IndexedVerifierText.Gp → List F
  | [] => [] | .tri _ _ p q r :: s => bitsF s ++ [wF r, wF q, wF p] | .one a :: s => bitsF s ++ [kF (sc HiddenVerifierText.i1 (x2 (vw (256 * a + 167)) (cs HiddenVerifierText.v0)))] | .cap c :: _ => [wF c]
def lvOf (zt : F) (n l : Nat) (r : List Nat × IndexedVerifierText.Sp) (rs : List (List Nat × IndexedVerifierText.Sp)) : Lv := let q := r.2.ix.flatMap (·.qs)
  ⟨zt, (r.1.take n).map wF, coin r.2, (q.take 4).map fun q => pack (ws 0 (q.ck.getD 0 - 1) 2), q.map fun q => ⟨bitsF q.gs, q.os.map wF, (q.cols.take (S.w l)).map wF⟩, rs.map (rn 2)⟩
def lvs : List Nat → Nat → List (List Nat × IndexedVerifierText.Sp) → List Lv
  | f :: s, l, a :: b :: r => lvOf S (coin a.2) 4 l b (r.take f) :: lvs s (l + 1) (r.drop f)
  | [], l, b :: r => [lvOf S 0 (3 * S.k l + 1) l b r]
  | _, _, _ => []
def inOf (r : List (List Nat × IndexedVerifierText.Sp)) : In := let o := S.LR + lgc S.J; let g := fun a n k => (sl r a n).map (rn k); let e := 13 * o + 174; let h := fun b => pack (ws b 193 3); let n := 7 + 6 * S.MR
  ⟨(ws 0 193 n).map kF, ((r.take 1).flatMap (·.1.take n)).map wF, (g 1 1 0)[0]!.2, h 1, h 2, g 2 (o + 15) 2, (g (o + 17) 1 2)[0]!,
    R 12 fun k => let a := o + 18 + (o + 13) * k; (g a (o + 4) 2 ++ g (a + o + 4) 7 3 ++ g (a + o + 11) 1 6 ++ g (a + o + 12) 1 5, if k = 0 then h 3 :: trip ((ws 4 193 57).map kF) else R 20 fun j => h (20 * k + j - 15)),
    g e 15 2, h 225, R (o + 10) fun j => h (226 + j), (g (e + 15) 1 32)[0]!, g (e + 16) (5 + lgc S.J) 2, lvs S (S.lv.tail.map (·.1)) 0 (r.drop (e + 21 + lgc S.J))⟩
def inp : In := inOf S (rounds (text S).sp [])
def pureS : Stm := { view S false with zs := (zs S (inp S)).flatMap F.l }
/-- The check of the cut form, on the pure text -/
def checkAsk (T : Array RowChecker.Row) (cap : Nat) (find : RowChecker.Row → Nat) (pc : List Nat) (m : HiddenVerifierText.Map) (p : Prog) (L : Lay) : Bool :=
  IndexedVerifierText.check (text S) T cap find m && p.port.map (·.2) == pc && CompiledCircuits.check T 0 (pureS S) find p { L with var := fun i => vr (m.c i) }
end CompiledCircuits.ServiceTables
