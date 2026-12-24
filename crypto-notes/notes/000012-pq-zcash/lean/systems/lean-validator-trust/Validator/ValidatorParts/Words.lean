import Validator.ValidatorParts.Lay
import Validator.ValidatorParts.LagrangeHelpers
import Validator.ValidatorParts.Pubs
import Validator.ValidatorParts.SealItems
/-! The public words of a group, and the test of a column at any place. -/
namespace ByteValidator
def kws (s : Str) (n : Nat) : V := (words s n).map (appLin PHI)
def symsGo : Nat → Str → V → V
  | 0, _, o => o
  | n + 1, s, o => symsGo n (s.drop 2) (o.push (sym s 0))
/-- Entry k is the sum of the values listed at k. -/
def scat (n : Nat) (l : List (Nat × F)) : V := l.foldl (fun a z => a.modify z.1 (· + z.2)) (.replicate n 0)
/-- The first six coins. -/
structure Cn where
  (M a c S aa : V)
  (r0 r1 r2 xi th : F)
def Tables.cn (T : Tables) (co : Str) : Cn := let o := co.drop (20480 + 16 * T.nv); let r := kws o 5
  ⟨kws co 640, kws (co.drop 10240) 640, kws (co.drop 20480) T.nv, kws (o.drop (80 + 2 * T.nO)) 640, tab T.nO fun k => sym o (80 + 2 * k),
    r[0]!, r[1]!, r[2]!, r[3]!, r[4]!⟩

/-! Weights of equations. -/
def bitsum (W : V) (w : Nat) : F := sum W.size fun b => if w.testBit b then W[b]! else 0
/-- What a piece adds to each source, if bit b weighs W b. -/
def Piece.terms (W : V) (p : Piece) : List (Nat × F) :=
  if p.m = 0 then (List.range p.n).map fun j => (p.s + j, W[p.d + j]!) else if p.m = 1 then [(p.s, sum p.n fun j => W[p.d + j]!)]
  else if p.m = 2 then (List.range p.n).map fun i => (p.s + i, sum p.n fun j => if i < j then W[p.d + j]! else 0) else [(p.s, bitsum W p.d)]
def byteSum (t : Array V) : Nat → Str → F → F
  | _, [], r => r
  | k, b :: s, r => byteSum t (k + 1) s (r + t[k]![b.1]!)
/-- What does not read coins. -/
structure Pre where
  xt : Array (List (Nat × F))
  (d0 d1 d2 : V)
  pad : Str
def Tables.pre (T : Tables) : Pre := ⟨T.xp.map (·.flatMap (Piece.terms ZE)), lagDen 64, lagDen 32, lagDen T.m3, padN 19⟩
structure Wt where
  (c La Lb Lc lam G8 A0 A1 : V)
def over {α : Type} (n : Nat) (f : Nat → List α) : List α := (List.range n).flatMap f
def scale (c : F) (l : List (Nat × F)) : List (Nat × F) := l.map fun z => (z.1, c * z.2)
structure AW where
  (y0 xi : F)
  (la X1 X2 X3 WE gz AL rw Xth Psi : V)
namespace Tables
variable (T : Tables) (P : Pre) (n : Cn) (x : Stmt)
def cls (f : Nat → F) : V := tab (8 * T.be) fun k => sum 64 fun a => if T.c (k / 8) a = k % 8 then f a else 0
def wts : Wt := let c := n.c; let La := lagWith P.d0 n.r0 64; let Lc := lagWith P.d2 n.r2 T.m3
  let s0 := T.cls (c[·]!); let aL := tab 64 fun a => c[a]! * La[a]!; let s1 := T.cls (aL[·]!)
  ⟨c, La, lagWith P.d1 n.r1 32, Lc, tab T.ne fun e => c[128 + e % 64]! * c[480 + e / 64]!, tab 512 fun b => c[64 + b / 16 % 4]! * ZE[8 * (b % 16) + b / 64]!,
    tab 8 fun k => sum T.be fun h => c[192 + h]! * s0[8 * h + k]!, tab 32 fun k => sum T.be fun h => c[192 + h]! * Lc[4 * h + k % 4]! * s1[8 * h + k / 4]!⟩
variable (u : Wt)
def _root_.ByteValidator.Wt.dk (q : Nat) : F := u.c[224 + q / 16]! * u.c[68 + q % 16]!
def _root_.ByteValidator.Wt.lw (q i s : Nat) : F := u.A1[4 * (q / 512) + s]! * u.Lb[i]! * u.dk q
def _root_.ByteValidator.Wt.L3 (h a i s : Nat) : F := u.La[a]! * (u.Lb[i]! * u.Lc[4 * h + s]!)
def y0 : F := let pu := kws x.pubs 33
  sum 4096 (fun q => let w := T.loc[q]!.C; if w = 0 then 0 else u.A0[q / 512]! * u.dk q * bitsum u.G8 w) +
  sum T.ne fun e => let q := T.E[e]!; u.lam[e]! * (lsum q.pub (pu[·]!) + appLin PHI (.ofNat q.k))
def la : V := scat 113 (over T.ne fun e => T.E[e]!.port.map (·, u.lam[e]!))
def WE : V := scat 28 (over 4096 fun q => T.loc[q]!.T.map fun z => (z.y, u.lw q z.i z.s * ZE[z.sh]!))
def wl : V := scat T.lp.size (over 4096 fun q => T.loc[q]!.L.map fun z => (z.pat, u.lw q z.i z.s))
def wx : V := scat T.xp.size (over T.ne fun e => (T.E[e]!.E.filter fun z => !z.byp || x.p = 1).map fun z => (z.pat, u.lam[e]! * u.L3 z.h z.a z.i z.s))
def uf : V := scat T.K (over (64 * T.be) fun k => T.P[k]!.map fun z => (z.f, u.c[k % 64]! * u.c[192 + k / 64]! *
  u.dk (512 * T.cl[k]! + 16 * z.to + z.pl) * u.L3 (k / 64) (k % 64) z.i z.s))
def tops : List (Nat × F) := let t := tab 64 fun k => spans (fun b => u.G8[8 * k + b]!) 8
  let g0 := bitsum u.G8 T.e0; let gp := byteSum t 0 P.pad g0; let uf := T.uf u
  over T.K fun f => let v := uf[f]!; let vp := v * gp; let r := x.recs.getD f []; let k := ntops r
    (List.range T.TN).map fun i => (64 + i, if f < x.e then if i < k then v * byteSum t 0 (topAt r i) g0 else vp else if i = 0 then 0 else vp)
def AL : V := let wl := T.wl u; let wx := T.wx x u
  scat 1664 (over T.lp.size (fun k => scale wl[k]! (T.lp[k]!.flatMap (Piece.terms u.G8))) ++ (T.tops P x u ++ over T.xp.size fun k => scale wx[k]! P.xt[k]!))
def geo (z r : F) : Nat → V
  | 0 => #[z]
  | k + 1 => let g := geo z r k; g.push (g[k]! * r)
def aw : AW := let u := T.wts P n
  let g0 := geo (u.Lb[0]! * u.Lc[0]!) (n.r0.pow 5) 62; let g1 := geo (u.Lc[0]! * u.La[0]!) (n.r1.pow 5) 30
  ⟨T.y0 x u, n.xi, T.la u, Xt n.r0 1 9, Xt n.r1 1 8, Xt n.r2 1 10, T.WE u, tab 4 fun i => n.c[64 + i]!, T.AL P x u,
    tab 4 fun s => sum T.be fun h => u.Lc[4 * h + s]!, Xt n.th 1 11, g0 ++ (g1 ++ geo (u.La[0]! * u.Lb[0]!) (n.r2.pow 5) T.m3)⟩
/-- Word 33, and words 1,447 .. PC - 1. -/
def awAt (A : AW) (k : Nat) : F :=
  if k < 1447 then A.y0 else if k < 1560 then A.la[k - 1447]! else if k < 1876 then A.X1[k - 1560]! else if k < 2032 then A.X2[k - 1876]!
  else if k < T.PW then A.X3[k - 2032]! else if k < T.PAL then A.WE[(k - T.PW) / 4]! * A.gz[(k - T.PW) % 4]!
  else if k < T.PRC then A.AL[(k - T.PAL + 1600) % 1664]!
  else if k < T.PT then let i := k - T.PRC; sum 4 fun s => if ubit RC[3 * s + i / 64]! (i % 64) then A.rw[s]! else 0
  else if k < T.PS then A.Xth[k - T.PT]! else if k < T.PU then A.Psi[k - T.PS]! else if k < T.PU + T.DL then A.xi * A.Xth[k - T.PU]! else 0
end Tables

/-! Columns. -/
def cb : Nat → Nat → Bool
  | 0, i => i == 0
  | _ + 1, 0 => true
  | m + 1, i + 1 => cb m i ^^ cb m (i + 1)
/-- The exponents of s^m. -/
def EX : Array (List Nat) := tab 10 fun m => ((List.range (m + 1)).filter (cb m)).map (2 ^ ·)
/-- From the values of a form on X^n to those on X_j; from coordinates on X_j to coefficients. -/
def toNov : Nat → V → V
  | 0, c => #[c[0]!]
  | m + 1, c => let e := EX[m]!; toNov m c ++ toNov m (tab (2 ^ m) fun k => lsum e fun i => c[k + i]!)
def toMon (a : Nat → F) : Nat → Nat → V
  | 0, o => #[a o]
  | m + 1, o => let lo := toMon a m o; let hi := toMon a m (o + 2 ^ m); let e := EX[m]!
    tab (2 ^ (m + 1)) fun k => lo.getD k 0 + lsum e fun i => if i ≤ k then hi.getD (k - i) 0 else 0
def quo (y : F) (sh : V) : Nat → V
  | 0 => #[0]
  | k + 1 => let c := quo y sh k; c.push (y * c[k]! + sh[1023 - k]!)
/-- Coordinates of x^i on the basis c, by elimination; Cn.inv tests the result. -/
def gauss (c : V) : V := Id.run do
  let mut a := c.extract 0 128
  let mut o := XB
  for k in [0:128] do
    let p := ((List.range' k (128 - k)).find? fun p => a[p]!.bit k).getD k
    a := a.swapIfInBounds p k; o := o.swapIfInBounds p k
    let x := a[k]!; let y := o[k]!
    for i in [0:128] do
      if i ≠ k ∧ a[i]!.bit k then a := a.modify i (· + x); o := o.modify i (· + y)
  return o
def Cn.inv (n : Cn) : Bool := let X := Xt n.th 1 7; let t := mkLin X; let o := gauss X; (List.range 128).all fun b => appLin t o[b]! == XB[b]!
def Cn.Mx (n : Cn) (X : V) : F := X[640]! + dot n.M X 640
def pows (a : V) : Nat → Array V
  | 0 => #[a]
  | e + 1 => let p := pows a e; let l := p[e]!; p.push (tab 640 fun j => l[j]! * a[j]!)
structure Cx where
  (IT sh cs wd : V)
  (ga pw : Array V)
  x128 : F
structure Cw where
  W : V
  mb : F
  deriving Inhabited
namespace Tables
variable (T : Tables) (P : Pre) (n : Cn)
def cx : Cx := let La := lagWith P.d0 n.r0 64; let Lb := lagWith P.d1 n.r1 32; let Lc := lagWith P.d2 n.r2 T.m3
  let sw := tab 17 fun u => if u = 0 then Lc[4 * T.be]! else if u = 1 then n.xi else n.xi * [n.r0, n.r1, n.r2][(u - 2) / 5]!.pow ((u - 2) % 5 + 1)
  ⟨gauss (Xt n.th 1 7), toMon (fun j => if j < 384 then 0 else n.S[j - 384]!) 10 0, T.g.map fun g => Lb[g % 32]! * Lc[g / 32]!,
    tab 2176 fun i => sw[i / 128]! * ZE[i % 128]!, tab 128 fun b => tab 64 fun c => XB[b]! * La[c]!, pows n.a (8 * T.NB), sb n.th 7⟩
/-- The weights of the slots at the point with values X of the X_j. -/
def colW (c : Cx) (X : V) : Cw :=
  let s := mkLin (tab 128 fun i => X[4 * i]!); let L := mkLin (tab 128 fun b => appLin s c.IT[b]!); let m := X[512]! + appLin L c.x128
  let β := tab 64 fun k => DUa[k % 16]! * sum 4 fun j => if BT[k / 16]!.testBit j then X[j]! else 0
  let Z := mkLin (tab 128 fun b => let g := c.ga[b]!; sum 64 fun k => β[k]! * appLin L g[k]!)
  let q := toNov 10 (quo X[1]! c.sh 1023); let mb := m * (n.Mx q * (n.Mx X)⁻¹)
  let vv := tab 640 fun j => mb * X[j]! + m * q[j]!
  let We := tab (8 * T.NB) fun e => if e = 0 then 0 else if e = 1 then mb else dot c.pw[e]! vv 640
  ⟨tab (64 * T.NB) fun j => (if j < 64 then sum 64 (fun k => (wideIx j k).elim 0 fun i => β[k]! * appLin L c.wd[i]!) + if j = 8 then m else 0
    else (if j - 64 < T.g.size then appLin Z c.cs[j - 64]! else 0) + if j - 64 < T.nO then n.aa[j - 64]! * m else 0) + We[j / 8]! * KA[j % 8]!, mb⟩
/-- The test of the column u at place p, after the coins co and the strings of rounds 2 and 7. -/
def keep (co m1 m6 : Str) (p : Nat) (u : Str) : Bool :=
  let n := T.cn co; let X := Xt (wt p) 1 10; let c := T.colW n (T.cx ⟨#[], lagDen 64, lagDen 32, lagDen T.m3, []⟩ n) X
  n.inv && n.Mx X != 0 && (phiInv (dotAt (symsGo T.ns (u.drop 32) #[]) 0 c.W 8 T.ns + (dot (symsGo 7008 (m6.drop 32) #[]) (Xt (wt p) 1 13) 7008 +
    c.mb * dot (kws (m1.drop 32) 640) X 640))).toNat % 2 ^ 16 == 0
end Tables
def Item.pl (T : Tables) (i : Item) : Array Nat := (placesOf 40 (i.co.drop T.n6)).toArray
/-- Words 0 .. 1,446 but 33. -/
def rawAt (x : Stmt) (pl : Array Nat) (k : Nat) : F :=
  if k < 28 then F.word (sl x.stub (60 * (k / 4)) 60) (k % 4) else if k < 30 then F.word x.a (k - 28) else if k < 32 then F.word x.nx (k - 30)
  else if k < 34 then F.ofNat x.p else if k < 42 then F.word (x.nf ((k - 34) / 4) ((k - 34) / 2 % 2)) (k % 2) else if k < 44 then F.word x.a' (k - 42)
  else if k < 47 then .ofBool (x.g.testBit (k - 44)) else if k < 447 then .ofBool (pl[(k - 47) / 10]!.testBit ((k - 47) % 10))
  else if (k - 447) / 25 + (k - 447) % 25 = pl[(k - 447) / 25]! / 1024 then 1 else 0
/-- w: the words of kinds 2, 4; y, mb: the points and the factors mb. -/
structure GW where
  (w y mb : V)
def GW.w5 (G : GW) (nu : V) : V :=
  let a := tab 40 fun q => Xt G.y[q]! nu[q]! 13; let b := tab 40 fun q => Xt G.y[q]! (nu[q]! * G.mb[q]!) 10
  tab 7648 fun k => if k < 7008 then sum 40 fun q => a[q]![k]! else sum 40 fun q => b[q]![k - 7008]!
namespace Tables
variable (T : Tables) (P : Pre) (i : Item)
/-- false: refuse the item. -/
def okW : Bool := let n := T.cn (i.co.take T.n6); let pl := i.pl T
  n.inv && (List.range 40).all fun q => let p := pl[q]!; q ≤ p / 1024 && p / 1024 ≤ q + 24 && n.Mx (Xt (wt p) 1 10) != 0
/-- The part that reads the coins only. -/
def cws (co : Str) : Array Cw := let n := T.cn (co.take T.n6); let pl := (placesOf 40 (co.drop T.n6)).toArray; let c := T.cx P n
  tab 40 fun q => T.colW n c (Xt (wt pl[q]!) 1 10)
def gwOf (cw : Array Cw) : GW := let pl := i.pl T; let A := T.aw P (T.cn (i.co.take T.n6)) i.st; let PC := T.PC; let N := 64 * T.NB
  ⟨tab (PC + 40 * N) fun k => if k < PC then if k < 1447 ∧ k ≠ 33 then rawAt i.st pl k else T.awAt A k else cw[(k - PC) / N]!.W[(k - PC) % N]!,
    tab 40 fun q => wt pl[q]!, tab 40 fun q => cw[q]!.mb⟩
def gw : GW := T.gwOf P i (T.cws P i.co)
end Tables
end ByteValidator
