import Recursion.Verifier
/-! The fold of the children's claims into an accumulator, as a program. -/
namespace Recursion
open TowerField RowChecker
/-- an accumulator format: row, id and block variables, and those of the region's table -/
structure Format where (ng ib nb n2 : Nat)
def Format.n1 (d : Format) := d.ng + d.nb + 13 + d.ib
def Format.rounds (d : Format) := max d.n1 d.n2
def Format.words (d : Option Format) := d.elim 0 fun d => 3 * (d.rounds + 1 + min d.n2 1)
namespace Prog
structure Claim where
  row : V
  skip : Option (Reg × Reg)
  tab : Option V
  (sel blk word : V) (v : Reg)
inductive Second
  | value (point : V) (v : Reg)
  /-- skip is the index of the claim whose Lagrange coefficients the bit rows share -/
  | region (k : RegionClaims) (a1 a2 : Reg) (s : V) (skip : Nat)
/-- the pads, and the words T', k', d' of their commitment -/
def commitPads (net : String) (n : Nat) : B (V × V) := do
  let (p, h) ← kh net "fp" (.replicate n none); let (m, d) ← kh net "fc" (.replicate 12 none); let tk ← words 15
  for q in [0:4] do enf ((tk.extract q (q + 8)).zip (m.extract 4)).toList (← lin [(one, m[q]!), (one, h[q]!), (one, tk[11 + q]!)])
  let sent ← words 4
  for i in [0:4] do eq sent[i]! d[i]!
  pure (p, tk ++ sent)
/-- f runs in the k-th part of the fold that lies in a copy -/
def inCopy (first k : Nat) (f : B α) : B α := do discard (emit (.jump (first + 2 * k))); let a ← f; discard (emit (.jump (first + 2 * k + 1))); pure a
def foldClaims (d : Format) (first : Nat) (cl : Array Claim) (sec : Array Second) (pads : V) : BT V := do
  let v2 ← sec.flatMapM fun x => (match x with
    | .value _ v => pure #[v]
    | .region k .. => do pure (#[← pack k.v3] ++ (← packs k.v4)) : B V)
  let mu ← powers (← chal) (cl.size + v2.size - 1); let mut t ← dot (cl.map (·.v) ++ v2) mu; let mut out : V := #[]; let mut p : V := #[]
  for i in [0:d.rounds] do
    let m ← elems 2; let st := (← get).st; let w ← (rng 0 3).mapM fun j => (add (pads.getD (3 * i + j) 0) st[j]! : B Reg)
    let r ← pack w; t ← mulAdd r (← mulAdd r m[1]! (← add t m[1]!)) m[0]!; out := out ++ w; p := p.push r
  let o := d.ng + d.nb; let (pr, br, wr, sr) := (p.extract 0 d.ng, p.extract d.ng o, p.extract o (o + 8), p.extract (o + 8) d.n1)
  let e64 ← eqTab (pr.extract 8 14) 64; let e32 ← eqTab (sr.extract 0 5) 32; let b64 ← eqTab (br.extract 0 6) 64
  let us ← cl.zipIdx.mapM fun (x, k) => (inCopy first k do
    let (f, l) ← match x.skip with
      | none => do pure (← eqPad x.row pr, #[])
      | some (y, s6) => do
        let l ← (rng 0 64).mapM fun i => do div s6 (← lin [(one, y)] (omega i))
        pure ((← eqPad x.row (pr.extract 0 8)).push (← dot l e64) ++ (← eqPad #[] (pr.extract 14)), l)
    let g ← match x.tab with
      | none => eqPad x.sel sr
      | some t => do pure (#[← dot t e32] ++ (← eqPad x.sel (sr.extract 5)))
    let h ← if x.blk.size = 64 then do pure (#[← dot x.blk b64] ++ (← eqPad #[] (br.extract 6))) else eqPad x.blk br
    pure (← prod (f ++ g ++ h ++ (← eqPad x.word wr)), l) : B (Reg × V))
  let s ← dot (us.map (·.1)) mu; let vw ← words 3
  if d.n2 = 0 then enf [(s, ← pack vw)] t; return out ++ vw
  let n := d.n2; let q := p.extract 0 n
  let tabs ← if sec.any (· matches .region ..) then do pure #[← eqTab (q.extract 0 6) 64, ← eqTab (q.extract 6 12) 64, ← eqTab (q.extract (n - 2)) 4] else pure #[]
  let u2 ← sec.zipIdx.flatMapM fun (x, k) => (inCopy first (cl.size + k) do match x with
    | .value point _ => do pure #[← prod (← eqPad point q)]
    | .region c a1 a2 s skip => do
      let b := n - 2 - c.y.size; let rows := q.extract 12 b; let em := tabs[2]!
      let column ← prod (((← eqPad (c.y.extract 8) (q.extract b (n - 10))) ++ (← eqPad c.y (q.extract (n - 10) (n - 2)))).push (← dot s tabs[1]!))
      let x ← dot us[skip]!.2 tabs[0]!; let y ← dot #[a1, a2] em em[2]!; let u ← prod ((← eqPad c.x rows) ++ #[x, y, column])
      if c.v4.isEmpty then pure #[u] else pure #[u, ← prod ((← eqPad c.row rows) ++ (← eqPad c.lane (q.extract 0 6)) ++ #[em[3]!, column])] : B V)
  let u2 ← dot u2 (mu.extract cl.size)
  let s ← prod ((← eqPad #[] (p.extract d.n1)).push s); let u2 ← prod ((← eqPad #[] (p.extract n)).push u2); let yw ← words 3
  enf [(s, ← pack vw), (u2, ← pack yw)] t; pure (out ++ vw ++ yw)
/-- the claim of a child's accumulator -/
def accClaim (c : Format) (p : V) : Claim := let o := c.ng + c.nb + 8
  ⟨p.extract 0 c.ng, none, none, p.extract o (o + 5 + c.ib), p.extract c.ng (c.ng + c.nb), p.extract (c.ng + c.nb) o, p[c.rounds]!⟩
/-- the two claims that a verifier leaves; pick names the child's id among ids -/
def newClaims (wide : Bool) (k : Claims) (ib : Nat) (ids : List Nat) (pick : V) : B (Array Claim) := do
  let idb ← (rng 0 ib).mapM fun b => lin ((ids.zip pick.toList).map fun (j, r) => (nT (j >>> b % 2), r))
  pure #[⟨k.xw, if wide then none else some (k.z, k.s6), some ((if wide then #[0, 0, 0] else #[]) ++ #[k.a1, k.a2, 1]), #[], k.s, k.rl, ← pack k.v1⟩,
    ⟨k.xg, none, some k.coef, idb, k.rw.extract 8, k.rw.extract 0 8, ← pack k.v2⟩]
end Prog
end Recursion
