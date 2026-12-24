import CommitFirst.KernelIrreducibilityTest
import CommitFirst.HashOracleLayer
import CommitFirst.DumpRelationDefinition
/-! The checker's tests on messages, coins and columns, in dense form. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4 GF Map pmap)
instance : Mul F := ⟨gf.mul⟩
instance : Inv F := ⟨gf.inv⟩
abbrev A := Array F
@[inline] def sum (n : Nat) (f : Nat → F) : F := n.fold (fun i _ r => r + f i) 0
@[inline] def prod (n : Nat) (f : Nat → F) : F := n.fold (fun i _ r => r * f i) 1
@[inline] def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := .ofFn (n := n) fun i => f i
def fr (n : Nat) (a : F) : F := (n % 128).repeat (fun a => a * a) a
def lin (f : F → F) : Map := .build (tab 128 fun i => f (.pow2 i))
def pows (a : F) (n : Nat) : A := gf.pows a n
/-- tensor of (u b, w b), b < n, low bit first -/
def ten (u w : Nat → F) : Nat → A
  | 0 => #[1]
  | n + 1 => let t := ten u w n; t.map (· * u n) ++ t.map (· * w n)
def bitsum (n c : Nat) (f : Nat → F) : F := sum n fun i => if c.testBit i then f i else 0
def add (a : A) (i : Nat) (x : F) : A := a.modify i (· + x)
/-! constants -/
def f32 : Map := lin (fr 32)
def fq (t : Nat) (a : F) : F := (t % 4).repeat f32.ap a
def trf (a : F) : F := sum 4 fun t => fq t a
def trm : Map := lin fun a => (Nat.repeat (fun p : F × F => (p.1 + p.2, p.2 * p.2)) 128 (0, a)).1
def CB : A := let q := Map.build (TerminalVerifier.Ext.gauss (tab 128 fun k => if k = 0 then .pow2 121 else fr 1 (.pow2 k) + .pow2 k))
  (Nat.repeat (fun p : A × F => (p.1.push p.2, q p.2)) 32 (#[], 1)).1
def om (x : Nat) : F := bitsum 28 x (CB[·]!)
def BS : A := tab 32 fun i => if i < 16 then CB[i]! else CB[i - 16]! * CB[16]!
def svm : Map := .build BS
def sv (x : UInt64) : F := svm ⟨x, 0⟩
def KA : A := #[1, 2, ⟨6, 0⟩, ⟨12, 0⟩]
def EB : A := tab 128 fun i => KA[i / 32]! * BS[i % 32]!
def DU : A := TerminalVerifier.Ext.gauss (tab 128 fun i => sum 128 fun j => if trm (.pow2 i * EB[j]!) = 1 then .pow2 j else 0)
def UA : A := tab 4 fun a => DU[32 * a]! * (trf DU[0]!)⁻¹
def prm : Map := lin fun a => trf (UA[0]! * a)
def TH : A := pows ⟨0x8187d87b4f75eff8, 0xda7b3ea2b391b469⟩ 64
def ekm : Map := .build TH
def ek (w : Nat) : F := ekm ⟨w.toUInt64, 0⟩
def sk (k : Nat) (a : F) : F := k.repeat (fun a => a * a + a) a
/-- X_e(z), e < 2^n -/
def nov (z : F) (n : Nat) : A := let s := tab n (sk · z); ten (fun _ => 1) (s[·]!) n
/-! polynomials over GF(2) as numbers -/
def cm (a b : Nat) : Nat := (a.log2 + 1).fold (fun i _ r => if a.testBit i then r ^^^ b <<< i else r) 0
def sN (k : Nat) : Nat := k.repeat (fun a => cm a a ^^^ a) 2
def xN (e : Nat) : Nat := (e.log2 + 1).fold (fun b _ r => if e.testBit b then cm (sN b) r else r) 1
def xS (m c : Nat) : Nat := m.fold (fun b _ r => if c.testBit b then r else cm (sN b ^^^ 1) r) 1
/-- times X in K[X]/(T + z), T monic of degree n over GF(2) -/
def mulX (T n : Nat) (z : F) (a : A) : A := let t := a[n - 1]!
  tab n fun i => (if i = 0 then t * z else a[i - 1]!) + if T.testBit i then t else 0
/-- a X^e, e < k -/
def shifts (T n : Nat) (z : F) (a : A) (k : Nat) : Array A := (k.repeat (fun p : Array A × A => (p.1.push p.2, mulX T n z p.2)) (#[], a)).1
/-- monomial coefficients of Σ a_c P_c -/
def mono (n : Nat) (P : Array Nat) (a : Nat → F) : A := tab n fun e => sum n fun c => if P[c]!.testBit e then a c else 0
def clog (a : Nat) : Nat := if a ≤ 1 then 0 else (a - 1).log2 + 1
/-- a level: mu = 2^m, J; LA = la0 of the X_e, GI = the dual basis X'_j -/
structure Lv where (m J : Nat) (Xc Xs : Array Nat) (LA GI : A)
def Lv.init (m J : Nat) : Lv := let t := (shifts (xN J) J 2 (tab J fun i => if i = 0 then 1 else 0) (8 * J)).map (·[J - 1]!)
  let la := fun p => bitsum (8 * J) p (t[·]!)
  ⟨m, J, tab (2 ^ m) xN, tab (2 ^ m) (xS m), tab (8 * J) fun e => la (xN e),
    TerminalVerifier.Ext.gauss (tab J fun j => sum J fun i => if la (cm (xN i) (xN j)) = 1 then .pow2 i else 0)⟩
namespace Lv
variable (L : Lv) (z : F)
def la (h : A) : F := sum h.size fun e => h[e]! * L.LA[e]!
def hz (h : A) : F := let X := nov z 10; sum h.size fun e => h[e]! * X[e]!
/-- B ↦ [B](sg(z)) -/
def br : F → F := let s := nov (nov z 10)[L.J]! 2; fun B => sum 4 fun a => trf (UA[a]! * B) * s[a]!
/-- B^_ic(z) at i mu + c from [B_icj](sg z) -/
def bh (r : Nat) (B : Nat → Nat → F) : Array A := let X := nov z 10; let Xd := tab L.J fun j => sum L.J fun i => if L.GI[j]!.bit i then X[i]! else 0
  pmap r fun i => tab (2 ^ L.m) fun c => sum L.J fun j => B i (c + 2 ^ L.m * j) * Xd[j]!
/-- de X^e -/
def dx (de : Nat → F) : Array A := shifts (sN L.m) (2 ^ L.m) z (mono (2 ^ L.m) L.Xc de) (2 ^ L.m)
/-- {de P_c}(x) / (s_m(x) + z) -/
def kx (D : Array A) (P : Array Nat) (x : F) : A := let n := 2 ^ L.m; let p := pows x n; let w := (sk L.m x + z)⁻¹
  let d := tab n fun e => (sum n fun i => D[e]![i]! * p[i]!) * w; tab n fun c => bitsum n P[c]! (d[·]!)
def unit (D : Array A) (eh : Nat → F) : Bool := let n := 2 ^ L.m; let a := mono n L.Xs eh
  n.all fun i _ => (sum n fun e => a[e]! * D[e]![i]!) = if i = 0 then 1 else 0
end Lv
structure Sh where (J q cap mt d p a gq id m gg J2 m2 q2 cap2 mt2 d2 pE pL a2 g2 net br chid lane rank NI RD : Nat) deriving Inhabited
namespace Sh
variable (s : Sh)
def mu := 2 ^ s.m
def Cn := 2 * s.mu * s.J
def CBn := clog s.Cn
def Kmid := 4 * s.mu * s.J + 4 * s.mu
def M2 := 2 ^ s.m2
def G2 := s.M2 * s.J2
def rE := (s.p + s.G2 - 1) / s.G2
def rL := (s.Kmid / 4 + s.G2 - 1) / s.G2
def gE := (s.rE + 3) / 4
def gT := s.gE + (s.rL + 3) / 4
def nh := if s.RD > 256 then 5 else 4
/-- rows that carry pin weights in the helper rounds -/
def nr := if 2 * s.RD ≤ 4 ^ s.nh then 4 ^ s.nh / 2 else 4 ^ s.nh
def np := s.pE + s.pL
def gb (a : Nat) := clog a + (s.gg - 3)
def iN := 3 + (s.NI + 9) / 8
def iE := s.iN + 1
def iH := s.iE + s.NI
def iT := s.iH + 12
def iU := s.iT + 1
def iC := s.iU + 8
def iF := s.iC + s.CBn
def iZ := s.iF + 7
def iS := s.iZ + 3
def iP := s.iS + 1 + s.nh
def rounds : List Rs := [{ w := 4 + 4 * s.mt, n := 2 * s.p }, { w := 4 * s.mt2, n := 2 * s.pE }, { w := 2 * s.pE, g := s.gb 10, lag := 4 }] ++
  .replicate ((s.NI + 9) / 8) { w := 0, g := s.gb 10 } ++ [{ w := 4, g := s.gb 4 }] ++ .replicate (s.NI + 12) { w := 4, g := s.gb 2 } ++ [{ w := 6, g := s.gb 4 }] ++
  .replicate (8 + s.CBn) { w := 4, g := s.gb 2 } ++ .replicate 7 { w := 2, g := s.gb 1 } ++
  [{ w := 4 * s.J, g := s.gb ((8 * s.J + 4 * s.mu + 5) * 5 / 3), sk := 14, n := s.p + s.mu }, { w := 4 * s.mt2, n := 2 * s.pL }, { w := 2 * s.pL, g := s.gq },
   { w := 2 * s.q, g := s.gb s.q }] ++ .replicate s.nh { w := 12, g := s.gb 6 } ++
  [{ w := 2 * s.mu + 2, g := s.gb 1 }, { w := 2, g := s.gb 1 }, { w := 4 * s.J2, g := s.gb (8 * s.J2 + 1) },
   { w := 2 * s.M2 - 2, g := s.gg, sk := 14, n := 2 * (s.np + s.M2) }, { w := 4 * s.G2 - 1, g := s.g2 }]
end Sh
/-- messages and coins by round -/
structure Tx where (M : Array Ln) (C : Array A)
namespace Tx
variable (t : Tx)
def m (r i : Nat) : F := ⟨t.M[r]![2 * i]!, t.M[r]![2 * i + 1]!⟩
def c (r i : Nat) : F := t.C[r]![i]!
def h32 (x : UInt64) (i : Nat) : UInt64 := if i % 2 = 0 then x &&& 0xffffffff else x >>> 32
def sy (r n : Nat) : A := tab n fun i => sv (h32 t.M[r]![i / 2]! i)
def pos (r n i : Nat) : Nat := let x := t.c r (1 + i / 4); (h32 (if i % 4 < 2 then x.lo else x.hi) i).toNat % 2 ^ n
/-- n rounds H from round r: the change of v; tensors with the first round on top -/
def hv (r n : Nat) : F := sum n fun b => (t.c (r + b) 0)⁻¹ * t.m (r + b) 0 + t.c (r + b) 0 * t.m (r + b) 1
def hx (r n : Nat) : A := ten (fun _ => 1) (fun b => t.c (r + n - 1 - b) 0) n
def hy (r n : Nat) : A := ten (fun _ => 1) (fun b => (t.c (r + n - 1 - b) 0)⁻¹) n
def nz (r n : Nat) : Bool := n.all fun b _ => t.c (r + b) 0 ≠ 0
end Tx
def deg4 (a : F) : Bool := fq 2 a ≠ a
/-- symbol k of a column -/
def csy (col : Ln) (k : Nat) : F := let b := fun i => (col[k / 8 * 4 + i]! >>> (8 * (k % 8)).toUInt64) &&& 255
  sv (b 0 ||| b 1 <<< 8 ||| b 2 <<< 16 ||| b 3 <<< 24)
/-- v claims Σ Ap(row) x(col) <ee, cell> -/
structure Fo where (v : F) (Ap ee : A)
section
open CompiledCircuits LayoutChecks
variable (s : Sh) (b : ByteArray) (B : DB) (t : Tx)
/-- the transposed pass; node c - 1 sits at c -/
def pull (w : Nat → Nat → F) : A := let n := wd b B.d.DG[0]!
  let a := Nat.fold 49152 (fun i _ a => add a (dg b B.d 0 (i / 12288) (i % 12288)) (w (i / 12288) (i % 12288))) (.replicate (21249 + n) 0)
  n.fold (fun j _ a => let i := n - 1 - j; let x := wd b (B.d.DG[0]! + 1 + i); let y := a[21249 + i]!; add (add (add a (f3 x 0) y) (f3 x 1) y) (f3 x 2) y) a
def front : Fo := let NI := s.NI; let c := fun i => t.c (2 + i / 8) (i % 8); let eta := t.c s.iN 0; let et := #[1, eta, eta * eta]
  let kap := ten (fun _ => 1) (fun i => c (NI + i)) 8; let nu := tab 16 fun j => kap[j]! * c (NI + 8); let m0 := eta * eta * eta + eta + 1
  let v := m0 * t.m s.iN 0 + m0 * eta * t.m s.iN 1 + sum NI fun i => let x := t.c (s.iE + i) 0; (x + c i) * t.m (s.iE + i) 0 + (x * x + c i) * t.m (s.iE + i) 1
  let eq := ten (fun i => t.c (s.iE + i) 0 + 1) (fun i => t.c (s.iE + i) 0) NI
  let un := tab 2 fun u => 1 + sum B.d.NB fun I => if (wd b (B.un + I)).testBit u then eq[I]! else 0
  let wo := tab 8 fun i => nu[8 + i / 3]! * et[i % 3]! * if i = 1 then un[0]! else if i = 2 ∨ i = 3 then un[1]! else 1
  let U := tab 12288 fun p => if p / 256 = 42 then wo[p / 64 - 164]! * TH[p % 64]! else if p / 256 = 44 then wo[p / 64 - 176]! * TH[p % 64]! else
    if p < 11584 then kap[p / 64]! * c (NI + 9) * .pow2 (p % 64) else if 12224 ≤ p ∧ p < 12268 then nu[if p % 64 < 32 then p % 64 / 8 else p % 64 - 28]! else 0
  let x := t.hx s.iH 12; let y := t.hy s.iH 12
  let wa := tab 12288 fun p => t.c s.iT (p / 4096) * x[p % 4096]!; let wb := tab 12288 fun p => t.m s.iT (p / 4096) * y[p % 4096]! * U[p]!
  let w := pull b B fun k p => if k = 0 then wa[p]! else if k = 1 then wb[p]! else if k = 2 then U[p]! else wa[p]! + wb[p]! + U[p]!
  let fm := (ten (fun _ => 1) (fun i => t.c s.iT (5 + i)) 2).map (· * t.c s.iT 4)
  let v := v + t.hv s.iH 12 + (sum 3 fun i => t.c s.iT i * t.m s.iT i) + (sum 4 fun i => fm[i]! * ek t.M[0]![i]!.toNat) + t.hv s.iU 8 + t.hv s.iC s.CBn
  let Rw := t.hx s.iU 8; let a := t.hy s.iU 8; let tt := t.hy s.iC s.CBn
  let ee := tab 64 fun z => (sum 163 fun k => w.getD (10497 + wd b (B.d.o + 64 * k + z)) 0 * a[cw k]!) + (sum 27 fun k => w[4097 + 64 * (44 + k) + z]! * a[vwd (44 + k)]!) +
    (if z < 60 then a[68 + z]! else 0) + a[63]! * TH[z]!
  let v := B.d.CN.foldl (fun v e => v + eq[e.1 % 65536]! * Rw[e.1 / 65536]! * bitsum 64 e.2 (ee[·]!)) v
  let top := B.BT.foldl (fun m q => max m q[3]!) (1024 * s.Cn)
  let G := B.d.rows.foldl (fun G q => let u := if q.kind = 3 then fm[q.slot]! else (if q.kind = 0 then wa else if q.kind = 1 then wb else U)[12224 + q.slot]! * eq[q.I]!
    q.e.foldl (fun G e => add G (1024 * e.1 + e.2.1) (u * sum 3 fun j => let f := e.2.2.2[j]!; if f = 0 then 0 else et[j]! * ek f)) G) (.replicate (top + 1) 0)
  let G := B.RB.foldl (fun G e => add G e[3]! (bitsum 64 e[2]! (fun i => w[4097 + 64 * e[4]! + i]!) * eq[e[0]!]!)) G
  let Ap := pmap s.RD fun i => Rw[63]! * sum s.Cn fun j => G[1024 * j + i]! * tt[j]!
  let Ap := B.BT.foldl (fun a q => add a (q[4]! % 1024) (G[q[3]!]! * Rw[68 + q[5]!]! * tt[q[4]! / 1024]!)) Ap
  ⟨v + G[1024 * s.Cn]!, B.d.RF.foldl (fun a e => add a (e >>> 40) (eq[e % 65536]! * Rw[e / 65536 % 256]! * tt[e >>> 24 % 65536]!)) Ap, ee⟩
def frontOk : Bool := t.nz s.iH 12 && t.nz s.iU 8 && t.nz s.iC s.CBn
end
variable (s : Sh) (t : Tx) (L1 L2 : Lv) (o : Fo)
/-- co_o for l rounds from round r, Frobenius step k -/
def cof (k : Nat) : Nat → Nat → A
  | 0, _ => #[1]
  | l + 1, r => let a := cof k l (r + 1); a ++ a.mapIdx fun i y => y * fr (128 - k * i) (t.c r 0)
def v3c : F := o.v + sum 7 fun i => fr (64 >>> i) (t.m (s.iF + i) 0) + t.c (s.iF + i) 0 * t.m (s.iF + i) 0
def ze := t.c s.iZ 0
def B1 : Array A := let x := t.hx s.iC s.CBn; let co := cof t 1 7 s.iF
  let fb := (Nat.repeat (fun p : Array A × A => (p.1.push p.2, p.2.map fun a => a * a)) 128 (#[], DU)).1
  let g := pmap 128 fun k => co[k]! * fr (128 - k) (sum 128 fun c => x[c / 64]! * o.ee[c % 64]! * fb[k]![c]!)
  let br := L1.br (ze s t); let N := lin fun y => br (Nat.fold 128 (fun k _ (p : F × F) => (p.1 + g[(128 - k) % 128]! * p.2, p.2 * p.2)) (0, y)).1
  L1.bh (ze s t) s.RD fun i n => N (o.Ap[i]! * x[2 * n]!)
def x1 (i : Nat) : Nat := t.pos (s.iZ + 2) (s.d + clog s.mt) i
def x2 (i : Nat) : Nat := t.pos (s.iP + 4) (s.d2 + clog s.mt2) i
def D1 := L1.dx (ze s t) fun c => t.c s.iZ (8 + s.p + c)
/-- gam_j / (x_s + xi_j) -/
def gx : Array A := pmap s.q fun i => let x := om (x1 s t i); tab s.p fun j => t.c s.iZ (8 + j) * (x + t.c 0 (8 + 2 * j))⁻¹
/-- weight of row i in T(x_s, .) -/
def Cs (Bh D g : Array A) : Array A := let ap := pmap s.p fun j => pows (t.c 0 (9 + 2 * j)) (s.nr / 4)
  pmap s.q fun u => let k := L1.kx (ze s t) D L1.Xs (om (x1 s t u)); let c := tab (s.nr / 4) fun e => sum s.p fun j => g[u]![j]! * ap[j]![e]!
    tab s.nr fun i => KA[i % 4]! * c[i / 4]! + if i < s.RD then sum s.mu fun e => Bh[i]![e]! * k[e]! else 0
def ga : A := (pows (t.c s.iS 0) (s.q + 1)).extract 1
def t4 (f : F → F) : A := ten (fun _ => 1) (fun b => fr (b % 2) (f (t.c (s.iP - 1 - b / 2) 0))) (2 * s.nh)
def final (C col : Array A) : Bool := let g := ga s t; let x := t4 s t id; let y := t4 s t (·⁻¹)
  (sum s.q fun u => g[u]! * t.m s.iS u) + (sum s.nh fun i => let r := s.iS + 1 + i; let a := t.c r 0; let c := a⁻¹
    c * c * c * t.m r 0 + c * c * t.m r 1 + c * t.m r 2 + a * t.m r 3 + a * a * t.m r 4 + a * a * a * t.m r 5) =
  sum s.q fun u => (sum s.RD fun i => x[i]! * col[u]![i]!) * sum s.nr fun i => y[i]! * (g[u]! * C[u]![i]!)
def Ms : A := tab s.q fun u => prod 4 fun k => sk s.m (om (x1 s t u)) + fq k (ze s t)
def w2 : F := let z := ze s t; let g := ga s t; let M := Ms s t
  UA[0]! * (prod 3 fun k => z + fq (k + 1) z) * Lv.hz z (t.sy s.iZ (8 * s.J)) + (sum s.q fun u => g[u]! * (M[u]! * prm (t.m s.iS u))) +
  (fq 2 (t.m s.iP s.mu) + t.c s.iP 0 * t.m s.iP s.mu) + (fq 1 (t.m (s.iP + 1) 0) + t.c (s.iP + 1) 0 * t.m (s.iP + 1) 0)
def z2 := t.c (s.iP + 2) 0
/-- B^' on rows E, then L -/
def B2 (gm : Array A) : Array A := let g := ga s t; let M := Ms s t; let co := cof t 32 2 s.iP; let br := L2.br (z2 s t)
  let N := tab 4 fun a => lin fun w => br (sum 4 fun k => co[k]! * fq (4 - k) (w * fq k UA[a]!))
  let gM := tab s.q fun u => g[u]! * M[u]!; let X := pmap s.q fun u => nov (om (x1 s t u)) 13; let Z := nov (ze s t) 9
  L2.bh (z2 s t) (s.rE + s.rL) fun i n => sum 4 fun a => N[a]! <| if i < s.rE then let j := i * s.G2 + n
      if j < s.p then sum s.q fun u => gM[u]! * prm (gm[u]![j]! * KA[a]!) else 0
    else let e := 4 * ((i - s.rE) * s.G2 + n) + a; if e < s.Kmid then (sum s.q fun u => g[u]! * X[u]![e]!) + Z[e / s.mu]! * t.m s.iP (e % s.mu) else 0
def pin2 (j k : Nat) : F := if j < s.pE then t.c 1 (8 + 2 * j + k) else t.c (s.iZ + 1) (8 + 2 * (j - s.pE) + k)
/-- test l at query u: (z'_l(x), the y terms, the weights of the rows) -/
def T2 (Bh : Array A) : Array (F × F × A) := let z := z2 s t; let k2 := 4 * s.G2 - 1; let zz := t.sy (s.iP + 4) (2 * k2); let r := s.iP + 3
  let hz := Lv.hz z (t.sy (s.iP + 2) (8 * s.J2 - 1)); let ap := tab s.np fun j => pows (pin2 s t j 1) s.gT
  let D := tab 2 fun l => L2.dx z fun c => t.c r (8 + l * (s.np + s.M2) + s.np + c)
  pmap (2 * s.q2) fun n => let l := n % 2; let x := om (x2 s t (n / 2)); let X := nov x 8; let k := L2.kx z D[l]! L2.Xs x; let kc := L2.kx z D[l]! L2.Xc x
    let g := tab s.np fun j => t.c r (8 + l * (s.np + s.M2) + j) * (x + pin2 s t j 0)⁻¹
    (sum k2 fun e => zz[l * k2 + e]! * X[e]!,
     (sum s.np fun j => g[j]! * if j < s.pE then t.m 2 j else t.m (s.iZ + 2) (j - s.pE)) + sum s.M2 fun c => kc[c]! * if c + 1 < s.M2 then t.m r c else hz,
     tab (s.rE + s.rL) fun i => let e := if i < s.rE then i else i - s.rE + 4 * s.gE
       KA[e % 4]! * (sum s.np fun j => if j < s.pE ∧ s.rE ≤ i then 0 else g[j]! * ap[j]![e / 4]!) + sum s.M2 fun c => Bh[i]![c]! * k[c]!)
def last (T : Array (F × F × A)) (col : Array A) : Bool :=
  (2 * s.q2).all fun n _ => T[n]!.1 = prm (T[n]!.2.1 + sum (s.rE + s.rL) fun i => T[n]!.2.2[i]! * col[n / 2]![i]!)
def refuse : Bool := s.p.all (fun j _ => deg4 (t.c 0 (8 + 2 * j))) && s.np.all (fun j _ => deg4 (pin2 s t j 0)) && deg4 (ze s t) && deg4 (z2 s t) && t.nz (s.iS + 1) s.nh
/-- the remaining steps of the check; c1, c2 = the symbols of the opened columns -/
def back (c1 c2 : Array A) : List Bool := let D := D1 s t L1; let g := gx s t
  [refuse s t, L1.la (t.sy s.iZ (8 * s.J)) = v3c s t o, L1.unit D (t.m s.iP), final s t (Cs s t L1 (B1 s t L1 o) D g) c1,
   L2.la (t.sy (s.iP + 2) (8 * s.J2 - 1)) = w2 s t, last s (T2 s t L2 (B2 s t L2 g)) c2]
end CommitFirst.ByteVerifier
