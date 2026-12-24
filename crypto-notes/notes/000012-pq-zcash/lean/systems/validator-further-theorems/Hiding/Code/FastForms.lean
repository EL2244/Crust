import Hiding.Code.ProverSimulator
/-! coreB and simB in a faster form; a theorem proves them equal. -/
namespace ByteValidator.Mk
open ApprovalWords SealProver
def ptab {α : Type} (n : Nat) (f : Nat → α) : Array α := (tab n fun i => Task.spawn fun _ => f i).map Task.get
/-- Values at w(o + e) from coordinates on X_i, and back; coefficients from coordinates. -/
def fft : Nat → Nat → V → V
  | 0, _, a => #[a[0]!]
  | n + 1, o, a => let h := 2 ^ n; let w := WT[o / h]!; let l := tab h fun i => a[i]! + w * a[h + i]!; fft n o l ++ fft n (o + h) (tab h fun i => l[i]! + a[h + i]!)
def ifft (v : V) : Nat → Nat → V
  | 0, o => #[v[o]!]
  | n + 1, o => let h := 2 ^ n; let w := WT[o / h]!; let l := ifft v n o; let r := ifft v n (o + h); let u := tab h fun i => l[i]! + r[i]!
    tab h (fun i => l[i]! + w * u[i]!) ++ u
def fitF (n : Nat) (f : Nat → F) : V := ifft (ptab (2 ^ n) f) n 0
def EY : Array (List Nat) := tab 13 fun m => ((List.range (m + 1)).filter (cb m)).map (2 ^ ·)
def toM (a : Nat → F) : Nat → Nat → V
  | 0, o => #[a o]
  | m + 1, o => let lo := toM a m o; let hi := toM a m (o + 2 ^ m); let e := EY[m]!
    tab (2 ^ (m + 1)) fun k => lo.getD k 0 + lsum e fun i => if i ≤ k then hi.getD (k - i) 0 else 0
def pad (n : Nat) (a : Nat → F) : V := tab 8192 fun i => if i < n then a i else 0
/-- T.bits, with no read past an array; a row as words of 64 components, and as symbols. -/
def bitsS (T : Tables) (X : Array (Array BRow)) : Bits := fun j c i => cell T j && let g := T.g.getD (j - 56) 0
  ((X.getD (64 * (g / 32 / 4) + c) #[]).getD (4 * (g % 32) + g / 32 % 4) #[]).getD (ie i) 0 = 1
def rowF (b : Bits) (j : Nat) : V × V := let a := tab 103936 fun n => b j (n % 64) (n / 64)
  (tab 1624 fun i => sum 64 fun c => if a[64 * i + c]! then XB[c]! else 0, pad 6496 fun I => sum 16 fun t => if a[16 * I + t]! then ZE[t]! else 0)
variable (T : Tables) (x : Stmt) (b : Bits) (A : Array (V × V)) (P : Pre)
def rowsF : Array (V × V) := ptab (max T.nw T.ns) (rowF b)
def m1F (M a : V) : Str :=
  let R := ptab T.nw fun j => let u := fft 13 0 (if j < 8 then pad 1 fun _ => 1 else pad 640 fun i => a[i]!.pow (j / 8 + 2)); let v := fft 13 0 A[j]!.2
    tab 8192 fun p => KA[j % 8]! * u[p]! * v[p]!
  let h := fitF 13 fun p => sum T.nw (R[·]![p]!)
  let e := red (toM (fun i => if i < 640 then M[i]! else if i = 640 then 1 else 0) 10 0).toList (toM (h[·]!) 13 0).toList
  let w := fitF 10 fun p => pev e (wt p); wbs 640 (w[·]!)
/-- What Ph reads of the first coordinate; Ph, with terms of weight 0 left out. -/
def fold1 (c : V) (r : F) : Wt × V × Array V := let u := T.wts P ⟨#[], #[], c, #[], #[], r, 0, 0, 0, 0⟩; let aL := tab 64 fun a => c[a]! * u.La[a]!
  let L := mkLin (tab 128 (u.La.getD · 0)); (u, T.cls (aL[·]!), tab T.nw fun j => if cell T j then A[j]!.1.map (appLin L) else #[])
def vF (N : V) (z : Array V) (Lb Lc : V) : V := let js := (((List.range T.nw).filter (cell T)).map fun j => let g := T.g[j - 56]!; (j, Lb[g % 32]! * Lc[g / 32]!)).filter (·.2 != 0)
  (Array.range 1624).map fun i => js.foldl (fun s y => s + y.2 * z[y.1]![i]!) 0 + Lc[4 * T.be]! * N[i]!
def ALF (u : Wt) : V := let wl := scat T.lp.size ((List.range 4096).flatMap fun q => (T.loc[q]!.L.filter (u.Lb[·.i]! != 0)).map fun z => (z.pat, u.lw q z.i z.s))
  let wx := scat T.xp.size ((List.range T.ne).flatMap fun e => ((T.E[e]!.E.filter fun z => !z.byp || x.p = 1).filter (u.Lb[·.i]! != 0)).map fun z => (z.pat, u.lam[e]! * u.L3 z.h z.a z.i z.s))
  scat 1664 ((List.range T.lp.size).flatMap (fun k => if wl[k]! = (0 : F) then [] else scale wl[k]! (T.lp[k]!.flatMap (Piece.terms u.G8))) ++
    ((if (T.uf u).all (· = 0) then [] else T.tops P x u) ++ (List.range T.xp.size).flatMap fun k => if wx[k]! = (0 : F) then [] else scale wx[k]! P.xt[k]!))
def PhF (N : V) (Q : Array V) (z : Wt × V × Array V) (r s t : F) : F := let c := z.1.c; let Lb := lagWith P.d1 s 32; let Lc := lagWith P.d2 t T.m3
  let u : Wt := {z.1 with Lb := Lb, Lc := Lc, A1 := tab 32 fun k => sum T.be fun h => c[192 + h]! * Lc[4 * h + k % 4]! * z.2.1[8 * h + k / 4]!}
  let v := vF T N z.2.2 Lb Lc; let e := tab 1664 fun n => (entIx n).elim 0 (v[·]!)
  let W := scat 28 ((List.range 4096).flatMap fun q => (T.loc[q]!.T.filter (Lb[·.i]! != 0)).map fun z => (z.y, u.lw q z.i z.s * ZE[z.sh]!)); let rw := tab 4 fun s => sum T.be fun h => Lc[4 * h + s]!
  dot e (ALF T x P u) 1664 + (if W.all (· = 0) then 0 else gatesV e (tab 192 fun i => sum 4 fun s => if ubit RC[3 * s + i / 64]! (i % 64) then rw[s]! else 0)
    (tab 112 fun i => W[i / 4]! * c[64 + i % 4]!)) + dot (v0 T Q r s t) (Tables.geo (Lb[0]! * Lc[0]!) (r.pow 5) 62 ++
    (Tables.geo (Lc[0]! * u.La[0]!) (s.pow 5) 30 ++ Tables.geo (u.La[0]! * Lb[0]!) (t.pow 5) T.m3)) T.DL
def slab (N : V) (Q : Array V) (c : V) (a : Nat) : F := let z := fold1 T A P c (wt a); sum 32 fun s => sum T.m3 fun d => PhF T x P N Q z (wt a) (wt s) (wt d)
def msgF (N : V) (Q : Array V) (col : Nat → Str) (n : Cn) : Nat → Str
  | 1 => m1F T A n.M n.a
  | 2 => let w := fitF 9 (slab T x A P N Q n.c); wbs 316 (w[·]!)
  | 3 => let z := fold1 T A P n.c n.r0; let w := fitF 8 fun s => sum T.m3 fun d => PhF T x P N Q z n.r0 (wt s) (wt d); wbs 156 (w[·]!)
  | 4 => let z := fold1 T A P n.c n.r0; let w := fitF 10 fun d => PhF T x P N Q z n.r0 n.r1 (wt d); wbs T.NP3 (w[·]!)
  | 5 => let v := vF T N (fold1 T A P n.c n.r0).2.2 (lagWith P.d1 n.r1 32) (lagWith P.d2 n.r2 T.m3) ++ v0 T Q n.r0 n.r1 n.r2; wbs (1624 + T.DL) (v[·]!)
  | 6 => let y := kws (m1F T A n.M n.a) 640; let d := T.cx ⟨#[], lagDen 64, lagDen 32, lagDen T.m3, []⟩ n
    let w := fitF 13 fun p => let X := Xt (wt p) 1 10; let c := T.colW n d X; sy (phiInv (dotAt (symsGo T.ns (col p) #[]) 0 c.W 8 T.ns + c.mb * dot y X 640)).toNat
    ubs 7008 (w[·]!)
  | i => msg T x b n i
/-- Columns; message i on the coins s. -/
def shownF : (Nat → Str) × (Str → Nat → Str) := let A := rowsF T b
  let E := ptab T.ns fun j => let a := A[j]!.2; tab 8 fun s => (fft 13 (8192 * s) a).map (phiInv · |>.toNat)
  let cl := fun p => if p < 65536 then (List.range T.ns).flatMap fun j => le 2 E[j]![p / 8192]![p % 8192]! else (col T b p).drop 32
  let P := T.pre; let N := ptab 1624 (wide b 0); let Q := QW T b
  (cl, fun s => msgF T x b A P N Q cl (T.cn s))
def bodyF : (Nat → Str) × (List Str → Str) := let y := shownF T x b; (y.1, fun cs => if cs.length < 7 then y.2 ((T.coS cs).take (upto T cs.length)) cs.length else [])
def aimF (po : Nat) (n : Cn) : F := let P := T.pre; let A := T.aw P n x; let z : Bits := fun _ _ _ => false
  let w := ptab 64 (slab T x (rowsF T z) P (ptab 1624 (wide z 0)) (QW T z) n.c); A.y0 + dot A.la (kws (le 1808 po) 113) 113 + sum 64 (w[·]!)
def coreF (c : Cfg) (f : List ByteArray) (y : Grp) : Body' := fun τ => let T := tbOf f y.x.br y.x.step; let X := fill2 T.K c y.x y.po y.w y.s y.z
  let s := close T (τ 0); bodyF T y.x (xr (xr (bitsS T X) (on (spare T) (τ 1))) (xr (on (free T) (τ 0)) (put 4 s)))
def simF (f : List ByteArray) (x : Stmt) (po : Nat) (cs : List Str) : Body' := fun τ => let T := tbOf f x.br x.step
  let n := T.cn ((T.coS cs).take T.n6); let y := aimF T x po n; let z := n.r0.pow 3 * y; let s := close T (τ 0)
  bodyF T x (xr (xr (put 4 y) (put 1 z)) (xr (on (free T) (τ 0)) (put 4 s)))
end ByteValidator.Mk
