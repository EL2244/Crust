import CommitFirst.RecordChecker
/-! Record bytes, and Dec (wire to record).  Dec is not trusted: the theorems count it as part of the prover. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4 u64 u32 by8 Map)
variable (s : Sh)
/-- n bytes from p as lanes -/
def rdL (b : ByteArray) (p n : Nat) : Ln := let c := b.extract p (p + n); tab ((n + 7) / 8) fun i => u64 c (8 * i)
def nbytes (i : Nat) : Nat := if i = s.iP + 2 then 32 * s.J2 - 4 else 8 * s.rounds[i]!.w
/-- a column of r symbols, the first z of them unsent -/
def rdC (b : ByteArray) (p r z : Nat) : Ln := tab (lanes r) fun l => let n := min 8 (r - l / 4 * 8)
  if l < 4 then (rdL b (p + l * (n - z)) (n - z))[0]! <<< (8 * z).toUInt64 else (rdL b (p + l / 4 * 32 - 4 * z + l % 4 * n) n)[0]!
def rdD (b : ByteArray) (p n : Nat) : List D4 := (List.range n).map fun i => .rd b (p + 32 * i)
def parse (b : ByteArray) : Option Rec := Id.run do
  let mut M : Array Ln := #[#[], #[]]; let mut N := #[0, 0]; let mut p := 64; let mut sL : D4 := {}; let mut col := #[]; let mut path := #[]
  for i in [2:s.iP + 5] do
    if i = s.iZ + 1 then M := M.push #[]; N := N.push 0; sL := .rd b p; p := p + 32; continue
    let n := nbytes s i; M := M.push (rdL b p n); N := N.push (u32 b (p + n)).toNat; p := p + n + 4
    if i = s.iZ + 2 then
      for _ in [0:s.q] do col := col.push (rdC b p s.RD 0); path := path.push (rdD b (p + 4 * s.RD) s.d); p := p + 4 * s.RD + 32 * s.d
      M := M.set! 0 (rdL b 0 32 ++ rdL b p (32 * s.mt)); p := p + 32 * s.mt
  let e := 4 * s.rE + 32 * s.d2; let f := e + 4 * s.rL + 32 * s.d2
  for (o, r) in [(0, s.rE), (e, s.rL)] do
    for u in [0:s.q2] do col := col.push (rdC b (p + f * u + o) r 0); path := path.push (rdD b (p + f * u + o + 4 * r) s.d2)
  p := p + f * s.q2; M := (M.set! 1 (rdL b p (32 * s.mt2))).set! (s.iZ + 1) (rdL b (p + 32 * s.mt2) (32 * s.mt2))
  return if p + 64 * s.mt2 = b.size then some ⟨M, N, .rd b 32, sL, col, path⟩ else none
def DM (α : Type) := (α → OP (Option Rec)) → OP (Option Rec)
instance : Monad DM := { pure := fun a k => k a, bind := fun p f k => p fun a => f a k }
def need (c : Bool) : DM Unit := fun k => if c then k () else .ret none
def seek (z : Nat → In) (g : Nat) : Nat → Nat → DM (Nat × Out)
  | 0, _ => fun _ => .ret none
  | f + 1, n => fun k => .ask (z n) fun o => if low g o.e.c then k (n, o) else seek z g f (n + 1) k
structure DS where (t : Tx) (N : Array Nat) (st : D4)
def stepAt (i : Nat) : Nat := ((s.rounds.take i).map (·.k)).sum
/-- round i with the least nonce in lo .. lo + n - 1 -/
def go (d : DS) (i : Nat) (m : Ln) (lo n : Nat) : DM DS := do
  let r := s.rounds[i]!; let a := stepAt s i; let l := r.blks s.lane a m 0; let o : Out ← fun k => walk k l.dropLast ⟨d.st, {}⟩
  let e := l.getLast!; let (nn, o) ← seek (fun n => ⟨e.1 + n.toUInt64, o.d, e.2.1, e.2.2⟩) r.g n lo
  let q : List Out ← fun k => sqz o.d k (r.tags s.lane (a + r.k)) []
  return ⟨⟨d.t.M.set! i m, d.t.C.set! i (coins r o q)⟩, d.N.set! i nn, o.d⟩
/-- a sent state after round i -/
def jump (d : DS) (i : Nat) (st : D4) : DM DS := do
  let r := s.rounds[i]!; let q : List Out ← fun k => sqz st k (r.tags s.lane (stepAt s (i + 1))) []
  return { d with t.C := d.t.C.set! i (coins r default q), st }
def cwi : Map := .build (TerminalVerifier.Ext.gauss EB)
def lnF (a : A) : Ln := a.flatMap fun x => #[x.lo, x.hi]
def lnD (a : Array D4) : Ln := a.flatMap fun x => #[x.a, x.b, x.c, x.d]
/-- 8 J symbols of h, those at J - 1 + a J solved, from n' on zero -/
def solveH (L : Lv) (b : ByteArray) (p n' : Nat) (v : F) : Ln := let J := L.J
  let h := tab (8 * J) fun e => if e < 4 * J ∧ e % J = J - 1 ∨ n' ≤ e then 0 else u32 b (p + 4 * (e - min 4 (e / J)))
  let z := Map.build (TerminalVerifier.Ext.gauss (tab 128 fun i => BS[i % 32]! * L.LA[J - 1 + i / 32 * J]!)) (v + L.la (h.map sv))
  let h := h.mapIdx fun e x => if e < 4 * J ∧ e % J = J - 1 then (z.shr (32 * (e / J))).lo &&& 0xffffffff else x
  tab (4 * J) fun i => h[2 * i]! ||| h[2 * i + 1]! <<< 32
/-- paths and tops from cap digests -/
def upd (id d mt cap w ys : Nat) (x : Array Nat) (col : Array Ln) (dg : Array D4) : DM (Array (List D4) × Ln) := do
  let q := x.size; need (q.all fun i _ => x[i] >>> d < mt && i.all fun j _ => x[j]! >>> ys ≠ x[i] >>> ys)
  let mut c : Array D4 := #[]; let mut P : Array (List D4) := .replicate q []; let mut n := 0
  for u in [0:q] do c := c.push (← fun k => leaf s.lane k id x[u]! w col[u]!)
  for h in [0:d] do
    let mut sb : Array D4 := #[]
    for u in [0:q] do
      match x.findIdx? (· >>> h = x[u]! >>> h ^^^ 1), x.findIdx? (· >>> h = x[u]! >>> h) with
      | some a, _ => sb := sb.push c[a]!
      | _, a => if a.getD u < u then sb := sb.push sb[a.getD u]! else sb := sb.push (dg.getD n {}); n := n + 1
    for u in [0:q] do
      let o : Out ← fun k => .ask (node s.lane id x[u]! h c[u]! sb[u]!) k
      c := c.set! u o.d; P := P.modify u (· ++ [sb[u]!])
  let mut T : Array D4 := #[]
  for i in [0:mt] do
    match x.findIdx? (· >>> d = i) with
    | some a => T := T.push c[a]!
    | _ => T := T.push (dg.getD n {}); n := n + 1
  need (n ≤ cap && (dg.extract n).all (· = {})); return (P, lnD T)
/-- a with Σ a_c col_c = e_0 -/
def solve (n : Nat) (col : Array A) : A := Id.run do
  let mut R := tab n fun i => (tab n fun c => col[c]![i]!).push (if i = 0 then 1 else 0)
  for c in [0:n] do
    R := R.swapIfInBounds c (((List.range' c (n - c)).find? fun i => R[i]![c]! ≠ 0).getD c)
    let w := R[c]![c]!⁻¹; let p := R[c]!.map (· * w); let R0 := R
    R := TerminalVerifier.pmap n fun i => if i = c then p else let y := R0[i]![c]!; R0[i]!.mapIdx fun j a => if j < c then a else a + y * p[j]!
  return R.map (·[n]!)
def nby (g : Nat) : Nat := if g < 9 then 0 else if g < 15 then 1 else 3
def dec (cid : D4) (dump b : ByteArray) : DM (Option Rec) := do
  let n := s.iP + 5; let L1 := Lv.init s.m s.J; let L2 := Lv.init s.m2 s.J2; let R := s.rounds.toArray
  let len := fun i => if i = s.iZ ∨ i = s.iP + 2 then 8 * R[i]!.w - 20 else if i = s.iZ + 1 then 32 else if i = s.iS then s.q * (4 * s.RD - 16) else
    if s.iS < i ∧ i < s.iP then 0 else if i = s.iP then 16 else if i < 2 then 32 else 8 * R[i]!.w
  let nb := fun i => if i = s.iZ + 2 ∨ i = n - 1 then 4 else if s.iS ≤ i ∧ i < s.iP then 0 else nby R[i]!.g
  let P := ((List.range n).scanl (fun p i => p + len i) 0).toArray; let f := 4 * (s.rE + s.rL) - 8
  let Q := ((List.range n).scanl (fun p i => p + nb i) (P[n]! + s.q2 * f)).toArray
  need (Q[n]! + 32 * s.cap + 64 * s.cap2 = b.size)
  let run := fun (d : DS) i m => let g := R[i]!.g; let c := ((rdL b Q[i]! (nb i)).getD 0 0).toNat; let h := if nb i = 4 then 0 else if g < 15 then g - 3 else g - 18
    if nb i = 0 then go s d i m 0 (32 <<< g) else go s d i m (c <<< h) (2 ^ h)
  let sE := D4.rd b 32; let sL := D4.rd b P[s.iZ + 1]!
  let mut d ← jump s ⟨⟨(Array.replicate n #[]).set! 0 (rdL b 0 32), .replicate n #[]⟩, .replicate n 0, cid⟩ 1 sE
  for i in [2:s.iZ] do d ← run d i (rdL b P[i]! (len i))
  need (frontOk s d.t); let o := front s dump (parseF dump) d.t
  d ← run d s.iZ (solveH L1 b P[s.iZ]! (8 * s.J - 1) (v3c s d.t o)); d ← jump s d (s.iZ + 1) sL; d ← run d (s.iZ + 2) (rdL b P[s.iZ + 2]! (len (s.iZ + 2)))
  let c1 := tab s.q fun u => rdC b (P[s.iS]! + u * (4 * s.RD - 16)) s.RD 4
  let (p1, t1) ← upd s 0 s.d s.mt s.cap (lanes s.RD) s.m (tab s.q (x1 s d.t)) c1 (rdD b Q[n]! s.cap).toArray
  d := { ← go s { d with st := cid } 0 (d.t.M[0]! ++ t1) 0 1 with st := d.st }
  let D := D1 s d.t L1; let g := gx s d.t; let mut B := Cs s d.t L1 (B1 s d.t L1 o) D g; let mut a := c1.map (cols · s.RD)
  d ← run d s.iS (lnF (tab s.q fun u => sum s.RD fun i => a[u]![i]! * B[u]![i]!))
  let ga := ga s d.t; a := a.mapIdx fun u c => c.map (· * ga[u]!)
  for i in [0:s.nh] do
    let k := 4 ^ (s.nh - 1 - i)
    d ← run d (s.iS + 1 + i) (lnF (tab 6 fun j => sum 16 fun e => if e / 4 ≠ e % 4 ∧ 3 + e / 4 = e % 4 + j + j / 3 then
      sum s.q fun u => sum k fun l => a[u]!.getD (e / 4 * k + l) 0 * B[u]!.getD (e % 4 * k + l) 0 else 0))
    let x := d.t.c (s.iS + 1 + i) 0; need (x ≠ 0); let fo := fun (p c : A) => tab k fun l => sum 4 fun e => p[e]! * c.getD (e * k + l) 0
    a := a.map (fo (pows x 4)); B := B.map (fo (pows x⁻¹ 4))
  d ← run d s.iP (lnF (solve s.mu (L1.Xs.map fun c => tab s.mu fun i => bitsum s.mu c (D[·]![i]!))) ++ rdL b P[s.iP]! 16)
  d ← run d (s.iP + 1) (rdL b P[s.iP + 1]! 16); d ← run d (s.iP + 2) (solveH L2 b P[s.iP + 2]! (8 * s.J2 - 1) (w2 s d.t))
  for i in [s.iP + 3:n] do d ← run d i (rdL b P[i]! (len i))
  let T := T2 s d.t L2 (B2 s d.t L2 g); let cL := tab s.q2 fun u => rdC b (P[n]! + f * u + 4 * s.rE - 8) s.rL 0; let mut cE := #[]
  for u in [0:s.q2] do
    let c := rdC b (P[n]! + f * u) s.rE 2; let y := cols c s.rE ++ cols cL[u]! s.rL
    let e := tab 2 fun l => let z := T[2 * u + l]!; #[z.1 + prm (z.2.1 + sum y.size fun i => z.2.2[i]! * y[i]!), prm z.2.2[0]!, prm z.2.2[1]!]
    let dt := e[0]![1]! * e[1]![2]! + e[0]![2]! * e[1]![1]!; need (dt ≠ 0)
    let z : Ln := tab 2 fun k => (cwi (dt⁻¹ * (e[0]![0]! * e[1]![2 - k]! + e[1]![0]! * e[0]![2 - k]!))).lo
    cE := cE.push (c.mapIdx fun l w => if l < 4 then w ||| (z[0]! >>> (8 * l).toUInt64) % 256 ||| (z[1]! >>> (8 * l).toUInt64) % 256 * 256 else w)
  let x := tab s.q2 (x2 s d.t); let p := Q[n]! + 32 * s.cap
  let (pE, tE) ← upd s 256 s.d2 s.mt2 s.cap2 (lanes s.rE) 0 x cE (rdD b p s.cap2).toArray
  let (pL, tL) ← upd s 512 s.d2 s.mt2 s.cap2 (lanes s.rL) 0 x cL (rdD b (p + 32 * s.cap2) s.cap2).toArray
  return some ⟨(d.t.M.set! 1 tE).set! (s.iZ + 1) tL, d.N, sE, sL, c1 ++ cE ++ cL, p1 ++ pE ++ pL⟩
/-- at most n calls, all in the slice; else refuse -/
def clip : Nat → OP (Option Rec) → OP (Option Rec)
  | _, .ret a => .ret a | 0, _ => .ret none
  | n + 1, .ask z k => if z.t.toNat / 2 ^ 54 = 4 ∧ z.t.toNat / 2 ^ 44 % 16 ∉ [0, 7, 8, 10] then .ask z fun o => clip n (k o) else .ret none
def decW (cid : D4) (dump w : ByteArray) : OP (Option Rec) := clip (2 ^ 20) (dec s cid dump w .ret)
def chkR (cid : D4) (dump : ByteArray) (R : Option Rec) : OP Nat := R.elim (.ret 99) (check s cid fun t c => verdict (alg s dump t c))
/-- the check of a wire; its first 32 bytes are the statement -/
def chkW (cid : D4) (dump w : ByteArray) : OP Nat := (decW s cid dump w).bind fun R => chkR s cid dump (R.filter fun R => d4 (pad R.M[0]! 4) 0 = .rd w 0)
/-- Parses a shape string; its fields are explained in the README of code/short-proofs/commit-first-block-proof -/
def Sh.read (t : String) (dump : ByteArray) : Option Sh := match ((t.replace ":" ",").splitOn ",").map (·.toNat!) with
  | [J, q, tx, d, p, a, gq, id, m, gg, 1, 0, 0, 0, 4, J2, m2, q2, tx2, d2, pE, pL, a2, g2, 1, 4, n, b, o, l, r] =>
    some ⟨J, q, tx / 32, tx % 32, d, p, a, gq, id, m, gg, J2, m2, q2, tx2 / 32, tx2 % 32, d2, pE, pL, a2, g2, n, b, o, l, r, (parseF dump).d.NI, (parseF dump).d.RD⟩
  | _ => none
end CommitFirst.ByteVerifier
