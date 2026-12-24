import CommitFirst.WireDecoder
/-! The executable checker of the one-tree form.  Round j has number j + 1 in the transcript; number 0 repeats number 1. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4 u32)
/-- the shape text with idle level-2 numbers (J' = 1, one top) and pE = p -/
def oneL (l : List Nat) : List Nat := ((l.set 15 1).set 18 1).set 20 l[4]!
variable (s : Sh)
def Sh.Kone := 4 * s.mu * s.J
def Sh.rounds1 : List Rs := { w := 4 + 4 * s.mt, n := 2 * s.p } :: (s.fr ++ (.replicate 7 { w := 2, g := s.gb 1 } ++
  { w := 4 * s.J, g := s.gb (8 * s.J + 3) } :: { w := 2 * s.mu - 2, g := s.gg, sk := 14, n := s.p + s.mu } :: { w := 2 * s.mu * s.J, g := s.gq } ::
  { w := 2 * s.q, g := s.gb s.q } :: (.replicate s.nh { w := 12, g := s.gb 6 } ++ [])))
variable (t : Tx)
/-- the transcript as the tree protocol's routines read it: gam, de beside ze; f in place of T_s -/
def tz (f : A) : Tx := ⟨tab s.iP fun i => if i = s.iS then tab (2 * s.q) fun j => if j % 2 = 0 then (gt f (j / 2)).lo else (gt f (j / 2)).hi else t.M[i]!,
  tab s.iP fun i => if i = s.iZ then tab (8 + s.p + s.mu) fun j => if j = 0 then ze s t else t.c (s.iZ + 1) j else t.C[i]!⟩
/-- the y and y' terms of T(x_s, .) -/
def Yt (L : Lv) (D g : Array A) : A := let hz := Lv.hz (ze s t) (t.sy s.iZ (8 * s.J))
  TerminalVerifier.pmap s.q fun u => let k := L.kx (ze s t) D L.Xc (om (x1 s t u))
    (sum s.p fun j => g[u]![j]! * t.m 2 j) + sum s.mu fun c => k[c]! * if c + 1 < s.mu then t.m (s.iZ + 1) c else hz
def zs : A := let z := t.sy (s.iZ + 2) s.Kone; tab s.q fun u => let X := nov (om (x1 s t u)) 13; sum s.Kone fun e => z[0 + e]! * X[e]!
def back1 (L : Lv) (o : Fo) (c : Array A) : List Bool := let t0 := tz s t #[]; let D := D1 s t0 L; let g := gx s t0; let Y := Yt s t L D g; let z := zs s t
  [s.p.all (fun j _ => deg4 (t.c 0 (8 + 2 * j))) && deg4 (ze s t) && t.nz (s.iS + 1) s.nh, L.la (t.sy s.iZ (8 * s.J)) = v3c s t o,
   s.q.all fun u _ => z[u]! = prm (t.m s.iS u), final s (tz s t (tab s.q fun u => t.m s.iS u + Y[u]!)) (Cs s t0 L (B1 s t L o) D g) c]
def alg1 (b : ByteArray) (col : Array Ln) : List Bool := frontOk s t ::
  back1 s t (.init s.m s.J) (front3 s b (parseF b) t) (tab s.q fun u => cols col[u]! s.RD)
def ops1 (R : Rec) : List Opn := (List.range s.q).map fun u => let x := x1 s t u; ⟨0, x, lanes s.RD, R.col[u]!, dz s.d R.path[u]!, d4 t.M[1]! (4 + 4 * (x >>> s.d))⟩
def range1 : Bool := s.q.all fun u _ => x1 s t u >>> s.d < s.mt
def Sh.adm1 (b : ByteArray) : Bool := cOk && s.fit && (let m := lkM (parseF b); lkOk (parseF b) (lkF m)) &&
  decide ((s.q ≤ 28 ∧ s.d + clog s.mt ≤ 32) ∧ 3 ≤ s.gg ∧ (s.rounds1.map (·.k)).sum ≤ 4096 ∧ ∀ r ∈ s.rounds1, (r.sk = 4 ∨ r.sk = 14) ∧ r.n ≤ 40000 ∧ r.g ≤ 64)
def msgs1 (R : Rec) : List (Rs × Ln × Nat) := s.rounds1.mapIdx fun i r => (r, pad R.M[i + 1]! r.w, if i = 0 then 0 else R.N[i + 1]!)
def dup {α : Type} [Inhabited α] (l : List α) : Array α := (l[0]! :: l).toArray
def check1 (cid : D4) (f : Tx → Array Ln → Nat) (R : Rec) : OP Nat :=
  chain s.lane (fun
    | none => .ret 1
    | some a => let t : Tx := ⟨dup ((msgs1 s R).map (·.2.1)), dup (a.map (·.2))⟩
      if a[0]!.1 = R.sE ∧ range1 s t then opens s.lane (fun ok => .ret (if ok then f t R.col else 3)) (ops1 s t R) else .ret 2) (msgs1 s R) 0 cid []
def cid1 (h : In → Out) (file b : ByteArray) : D4 := let n := file.size / 8
  let w := #[0x706663, s.J, s.q, s.d, 0, s.p, s.a, s.gq, s.gg - 3, n, 7, s.id, 4, s.m, 1, s.gg, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
    s.cap, s.mt, 0, 0, 4, s.net, s.br, s.chid, s.lane, s.rank]
  cch s.lane h 0 1 (fun i => if i = 0 then (b.size / 8).toUInt64 else 0) <| cch s.lane h 10 (b.size / 8) (fun i => TerminalVerifier.u64 b (8 * i)) <|
    cch s.lane h 8 n (fun i => TerminalVerifier.u64 file (8 * i)) <| cch s.lane h 7 40 (fun i => (w.getD i 0).toUInt64) {}
def parse1 (b : ByteArray) : Option Rec := Id.run do
  let mut M : Array Ln := #[#[], #[]]; let mut N := #[0, 0]; let mut p := 64; let mut col := #[]; let mut path := #[]
  for i in [2:s.iP] do
    let n := 8 * s.rounds1[i - 1]!.w; M := M.push (rdL b p n); N := N.push (u32 b (p + n)).toNat; p := p + n + 4
    if i = s.iZ + 2 then
      for _ in [0:s.q] do col := col.push (rdC b p s.RD 0); path := path.push (rdD b (p + 4 * s.RD) s.d); p := p + 4 * s.RD + 32 * s.d
      M := M.set! 1 (rdL b 0 32 ++ rdL b p (32 * s.mt)); p := p + 32 * s.mt
  return if p = b.size then some ⟨M, N, .rd b 32, {}, col, path⟩ else none
/-! Dec, not trusted -/
def go1 (d : DS) (i : Nat) (m : Ln) (lo n : Nat) : DM DS := do
  let r := s.rounds1[i - 1]!; let a := ((s.rounds1.take (i - 1)).map (·.k)).sum; let l := r.blks s.lane a m 0; let o : Out ← fun k => walk k l.dropLast ⟨d.st, {}⟩
  let e := l.getLast!; let (nn, o) ← seek (fun n => ⟨e.1 + n.toUInt64, o.d, e.2.1, e.2.2⟩) r.g n lo
  let q : List Out ← fun k => sqz o.d k (r.tags s.lane (a + r.k)) []
  return ⟨⟨d.t.M.set! i m, d.t.C.set! i (coins r o q)⟩, d.N.set! i nn, o.d⟩
def dec1 (dump b : ByteArray) : DM (Option Rec) := do
  let n := s.iP; let L := Lv.init s.m s.J; let R := dup s.rounds1; let f := 4 * s.RD - 20
  let len := fun i => if i = s.iZ then 8 * R[i]!.w - 20 else if i = s.iZ + 2 then 8 * R[i]!.w - 4 else if i = s.iS then s.q * f else
    if s.iS < i then 0 else if i < 2 then 32 else 8 * R[i]!.w
  let nb := fun i => if i = s.iZ + 2 then 4 else if s.iS ≤ i then 0 else nby R[i]!.g
  let P := ((List.range n).scanl (fun p i => p + len i) 0).toArray; let Q := ((List.range n).scanl (fun p i => p + nb i) P[n]!).toArray
  need (Q[n]! + 32 * s.cap = b.size)
  let run := fun (d : DS) i m => let g := R[i]!.g; let c := ((rdL b Q[i]! (nb i)).getD 0 0).toNat; let h := if nb i = 4 then 0 else if g < 15 then g - 3 else g - 18
    if nb i = 0 then go1 s d i m 0 (32 <<< g) else go1 s d i m (c <<< h) (2 ^ h)
  let sE := D4.rd b 32; let q : List Out ← fun k => sqz sE k (R[0]!.tags s.lane R[0]!.k) []
  let mut d : DS := ⟨⟨(Array.replicate n #[]).set! 0 (rdL b 0 32), (Array.replicate n #[]).set! 0 (coins R[0]! default q)⟩, .replicate n 0, sE⟩
  for i in [2:s.iZ] do d ← run d i (rdL b P[i]! (len i))
  need (frontOk s d.t); let o := front s dump (parseF dump) d.t
  d ← run d s.iZ (solveH L b P[s.iZ]! (8 * s.J - 1) (v3c s d.t o))
  for i in [s.iZ + 1:s.iS] do d ← run d i (rdL b P[i]! (len i))
  let t0 := tz s d.t #[]; let D := D1 s t0 L; let g := gx s t0; let Y := Yt s d.t L D g; let z := zs s d.t; let mut B := Cs s t0 L (B1 s d.t L o) D g
  let B0 := B; let T := fun (a : A) (u : Nat) => Y[u]! + sum s.RD fun i => a[i]! * B0[u]![i]!
  need (s.q.all fun u _ => prm B0[u]![4]! ≠ 0)
  let c1 := tab s.q fun u => let c := rdC b (P[s.iS]! + u * f) s.RD 5; let y := (cwi ((z[u]! + prm (T (cols c s.RD) u)) * (prm B0[u]![4]!)⁻¹)).lo
    c.mapIdx fun l w => if l < 4 then w ||| ((y >>> (8 * l).toUInt64) % 256) <<< 32 else w
  let (p1, t1) ← upd s 0 s.d s.mt s.cap (lanes s.RD) s.m (tab s.q (x1 s d.t)) c1 (rdD b Q[n]! s.cap).toArray
  let mut a := c1.map (cols · s.RD)
  d ← run d s.iS (lnF (a.mapIdx fun u c => T c u))
  let ga := ga s d.t; a := a.mapIdx fun u c => c.map (· * ga[u]!)
  for i in [0:s.nh] do
    let k := 4 ^ (s.nh - 1 - i)
    d ← run d (s.iS + 1 + i) (lnF (tab 6 fun j => sum 16 fun e => if e / 4 ≠ e % 4 ∧ 3 + e / 4 = e % 4 + j + j / 3 then
      sum s.q fun u => sum k fun l => a[u]!.getD (e / 4 * k + l) 0 * B[u]!.getD (e % 4 * k + l) 0 else 0))
    let x := d.t.c (s.iS + 1 + i) 0; need (x ≠ 0); let fo := fun (p c : A) => tab k fun l => sum 4 fun e => p[e]! * c.getD (e * k + l) 0
    a := a.map (fo (pows x 4)); B := B.map (fo (pows x⁻¹ 4))
  return some ⟨d.t.M.set! 1 (d.t.M[0]! ++ t1), d.N, sE, {}, c1, p1⟩
def decW1 (dump w : ByteArray) : OP (Option Rec) := clip (2 ^ 20) (dec1 s dump w .ret)
def chkR1 (cid : D4) (dump : ByteArray) (R : Option Rec) : OP Nat := R.elim (.ret 99) (check1 s cid fun t c => verdict (alg1 s t dump c))
def chkW1 (cid : D4) (dump w : ByteArray) : OP Nat := (decW1 s dump w).bind fun R => chkR1 s cid dump (R.filter fun R => d4 (pad R.M[1]! 4) 0 = .rd w 0)
def Sh.read1 (t : String) (dump : ByteArray) : Option Sh := match ((t.replace ":" ",").splitOn ",").map (·.toNat!) with
  | [J, q, tx, d, p, a, gq, id, m, gg, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, n, b, o, l, r] =>
    some ⟨J, q, tx / 32, tx % 32, d, p, a, gq, id, m, gg, 1, 0, 0, 0, 1, 0, p, 0, 0, 0, n, b, o, l, r, (parseF dump).d.NI, (parseF dump).d.RD⟩
  | _ => none
end CommitFirst.ByteVerifier
