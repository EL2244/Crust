import Verifier.BlakeHashPrimitives
/-! Parameter lines, coins, the transcript, hidden words. One-block calls only. -/
namespace TerminalVerifier
/-- one line of a parameter text -/
abbrev LP := List (String × String)
def LP.s (p : LP) (k : String) : String := (p.lookup k).getD ""
def LP.i (p : LP) (k : String) (d : Nat := 0) : Nat := ((p.lookup k).bind (·.toNat?)).getD d
/-- list "a,bxn,..", part number of "/" taken cyclically -/
def LP.v (p : LP) (k : String) (part : Nat := 0) : List Nat := if p.s k = "" then [] else
  let a := (p.s k).splitOn "/"; ((a.getD (part % a.length) "").splitOn ",").flatMap fun t =>
    let e := (t.splitOn "x").map fun x => x.toNat?.getD 0; .replicate (e.getD 1 1 % 128) (e.getD 0 0)
structure Par where (g : LP) (ly : Array LP) deriving Inhabited
/-- coins of one draw, read in groups of 1,024 bytes -/
structure Xof where (co : Co) (g : Nat := 0) (buf : ByteArray) (pos : Nat := 0)
def Co.half (c : Co) (h : Nat) : ByteArray := if e : h < 131070 then ⟨(c.more ⟨h, e⟩).toArray⟩ else .empty
def Co.xof (c : Co) : Xof := { co := c, buf := ⟨c.one.toArray⟩ }
/-- n = 1 or 2 halves -/
def Xof.group (x : Xof) (gi : Nat) (n : Nat := 2) : ByteArray := if n = 1 then x.co.half (2 * gi) else x.co.half (2 * gi) ++ x.co.half (2 * gi + 1)
abbrev X := StateM Xof
@[inline] def X.get {α} (n : Nat) (f : ByteArray → Nat → α) : X α := fun x =>
  if x.pos + n > x.buf.size then let b := x.group x.g; (f b 0, { x with g := x.g + 1, buf := b, pos := n }) else (f x.buf x.pos, { x with pos := x.pos + n })
def X.u32 : X UInt64 := .get 4 TerminalVerifier.u32
def X.u64 : X UInt64 := .get 8 TerminalVerifier.u64
def X.f : X F := .get 16 u128
def X.many {α} (n : Nat) (f : X α) : X (Array α) := (Array.range n).mapM fun _ => f
/-- reserve n groups; gives the first number -/
def X.skip (n : Nat) : X Nat := fun x => (x.g, { x with g := x.g + n, pos := x.buf.size })
def X.pick (n q : Nat) : Nat → List Nat → X (List Nat)
  | 0, a => pure a
  | f + 1, a => if a.length = q then pure a else do let y := (← X.u64).toNat % 2 ^ (n.log2 + 1); pick n q f (if y < n ∧ y ∉ a then y :: a else a)
/-- q distinct values below n, sorted (fewer only after 9,999 tries) -/
def X.draw (n q : Nat) : X (Array Nat) := (·.mergeSort.toArray) <$> X.pick n q 9999 []
/-- a chain of hidden calls: bits of data, tag of its first call (call b adds b 2^40), iv = chained from these 32 bytes;
its digest is dig or lies at byte off of job par; ob = 0 for a dummy; fz low tag bits of the last call, or the last pn data bits, are free; sp: framed sponge calls -/
structure Job where
  (bits : Nat) (tg : UInt64) (par : Option Nat := none) (off : Nat := 0) (dig : ByteArray := zeros 32) (iv : Option ByteArray := none)
  (ob : Nat := 256) (fz pn : Nat := 0) (sp : Bool := false) deriving Inhabited
def nblk (len : Nat) (st : Bool) : Nat := max 1 ((len + if st then 127 else 95) / 128)
def Job.nb (j : Job) : Nat := let n := (j.bits + j.pn + 7) / 8; if j.sp then (n + if j.iv.isSome then 205 else 173) / 167 else nblk n j.iv.isSome
def Job.cap (j : Job) : Nat := (if j.sp then 1336 * j.nb - 312 else 1024 * j.nb) + if j.iv.isSome then 0 else 256
/-- verifier programs: reads of the proof, steps of the chain, other calls of G -/
inductive Pg (α : Type) : Type
  | ret (a : α) | fail (why : String)
  | read (n : Nat) (k : ByteArray → Pg α) | pre (k : ByteArray → Pg α)
  | part (y : Nat) (k : Unit → Pg α) | start (cv : D4) (m : Dat) (k : D4 → Pg α) | nam (m : Dat) (k : Unit → Pg α) | abs (p : ByteArray) (k : Unit → Pg α)
  | draw (kind : String) (thr lo n : Nat) (k : Co → Pg α) | ask (t h j i : Nat) (cv : D4) (m : Dat) (k : Cell → Pg α)
def Pg.bind {α β} (f : α → Pg β) : Pg α → Pg β
  | ret a => f a | fail s => fail s
  | read n k => read n fun x => (k x).bind f | pre k => pre fun x => (k x).bind f | part y k => part y fun x => (k x).bind f
  | start c m k => start c m fun x => (k x).bind f | nam m k => nam m fun x => (k x).bind f | abs p k => abs p fun x => (k x).bind f
  | draw s t l n k => draw s t l n fun x => (k x).bind f | ask t h j i c m k => ask t h j i c m fun x => (k x).bind f
@[inline] def Pg.bind' {α β} (p : Pg α) (f : α → Pg β) : Pg β := match p with
  | ret a => f a | p => p.bind f
@[reducible, always_inline] instance : Monad Pg := { pure := .ret, bind := Pg.bind' }
inductive OP (α : Type) : Type | ret (a : α) | ask (z : In) (k : Cell → OP α)
def OP.run {α} (h : In → Cell) : OP α → α
  | ret a => a | ask z k => (k (h z)).run h
/-- top: only part 0 may be entered (else: never) -/
structure St where (pf : ByteArray) (top : Bool) (rd gl nc rnd alen : Nat := 0) (st : D4 := {}) (log : Array String := #[])
def St.steps {β} (t : Nat) (k : St → OP β) : List Dat → St → OP β
  | [], s => k s
  | m :: l, s => .ask ⟨tgNode s.gl t 0 0 0 s.nc, s.st, m⟩ fun c => steps t k l { s with st := c.d, nc := s.nc + 1 }
def blocks88 (p : ByteArray) : List Dat := (List.range ((p.size + 87) / 88)).map fun i => .rd p (88 * i)
def St.pt (s : St) (thr n : Nat) : In := ⟨tgNode s.gl 2 0 0 (if thr = 0 then 0 else 63 - thr.log2) s.nc, s.st,
  { r := ⟨n.toUInt64, (s.rnd % 4294967296 + 4294967296 * s.alen).toUInt64, s.nc.toUInt64, 0⟩ }⟩
def St.scan {β} (s : St) (thr : Nat) (k : Option Cell → OP β) : Nat → Nat → OP β
  | 0, _ => k none
  | f + 1, n => .ask (s.pt thr n) fun c => if thr = 0 ∨ c.test.toNat < thr then k (some c) else scan s thr k f (n + 1)
def St.pre (s : St) : ByteArray := p32 (slice s.pf 0 s.rd) s.rd.toUInt64
/-- one absorb at most between two draws -/
def Pg.op {α} : Pg α → St → OP (Except String α × St)
  | ret a, s => .ret (.ok a, s) | fail e, s => .ret (.error e, s)
  | read n k, s => if s.rd + n ≤ 8 * s.pf.size then (k (slice s.pf s.rd n)).op { s with rd := s.rd + n } else .ret (.error "short proof", s)
  | pre k, s => (k s.pre).op s
  | part y k, s => if (y % 4 = 0) = s.top then (k ()).op { s with gl := y } else .ret (.error "part", s)
  | start cv m k, s => if s.alen = 0 then .ask ⟨tgNode s.gl 0 0 0 0 s.nc, cv, m⟩ fun c => (k c.d).op { s with st := c.d, nc := 0 } else .ret (.error "absorb", s)
  | nam m k, s => s.steps 9 (k ()).op [m]
  | abs p k, s => if s.alen = 0 ∧ p.size < 4294967296 then St.steps 1 (k ()).op (blocks88 p) { s with alen := p.size } else .ret (.error "absorb", s)
  | draw kind thr lo n k, s => s.scan thr (fun
      | none => .ret (.error "no nonce", s)
      | some c => (k c.co).op { s with st := c.d, nc := s.nc + 1, rnd := s.rnd + 1, alen := 0, log := s.log.push s!"{kind} {thr} {s.rd} {hex c.d.a.toNat 16}" }) n lo
  | ask t h j i cv m k, s => .ask ⟨tgNode s.gl t h j 0 i, cv, m⟩ fun c => (k c).op s
structure Ch where
  (img list table ep : ByteArray) (fmt : Nat) (par : Par) (ly mi : Nat := 0) (sid : D4 := {}) (jobs : Array Job := #[])
def Ch.k0 (c : Ch) : ByteArray := c.sid.bytes
abbrev M := StateT Ch Pg
/-- no handler is ever run -/
instance : MonadExcept String M := ⟨fun s _ => .fail s, fun p _ => p⟩
@[inline] def eff {α} (p : (α → Pg (α × Ch)) → Pg (α × Ch)) : M α := fun c => p fun a => .ret (a, c)
def need (c : Bool) (why : String) : M Unit := if c then pure () else throw why
/-- the line of the layer in hand; is it the last -/
def lp : M LP := do let c ← get; return c.par.ly[c.ly]!
def term : M Bool := do let c ← get; return c.ly + 1 = c.par.ly.size
def getB (k : Nat) : M ByteArray := eff (.read k)
def get64 (k : Nat) : M UInt64 := (u64 · 0) <$> getB k
def getF (k : Nat) : M F := (u128 · 0) <$> getB k
/-- n symbols of L bits, not absorbed -/
def getS (n L : Nat) : M (Array UInt64) := (fun b => (Array.range n).map fun i => bits b (i * L) L) <$> getB (n * L)
def golomb (m : Nat) : M Nat := do
  let mut q := 0
  for _ in [0:401] do
    if (← get64 1) = 0 then break
    q := q + 1
  need (q ≤ 400) "golomb"
  if m ≤ 1 then return q * m
  let k := (m - 1).log2 + 1; let c := 2 ^ k - m; let r := (← get64 (k - 1)).toNat
  return q * m + (← if r < c then pure r else do pure (2 * r + (← get64 1).toNat - c))
def absorb (p : ByteArray) : M Unit := eff (.abs p)
def name (d : D4) (k h i : UInt64) : M Unit := eff (.nam { l := d, r := ⟨k % 4294967296 + h <<< 32, i % 4294967296, 0, 0⟩ })
def hash (t h j i : Nat) (cv : D4) (m : Dat) : M D4 := (·.d) <$> eff (.ask t h j i cv m)
def rise (k : Nat) : Nat → Nat → List D4 → M D4
  | 0, _, t => pure (t.headD {})
  | f + 1, h, t => let a := t.toArray; do rise k f (h + 1) (← (List.range ((a.size + 1) / 2)).mapM fun i => hash k h 0 i {} { l := a.getD (2 * i) {}, r := a.getD (2 * i + 1) {} })
def hgt (n : Nat) : Nat := if n ≤ 96 then 0 else ((n - 1) / 96).log2 + 1
/-- digest tree: 96 bytes a leaf, arity 2, zero filled -/
def gtree (k : Nat) (p : ByteArray) : M D4 := do
  rise k (hgt p.size) 1 (← (List.range ((p.size - 1) / 96 + 1)).mapM fun i => hash k 0 0 i (.rd p (96 * i)) { l := .rd p (96 * i + 32), r := .rd p (96 * i + 64) })
def nameTree (k : Nat) (p : ByteArray) (i : Nat) : M Unit := do name (← gtree k p) k.toUInt64 (hgt p.size).toUInt64 i.toUInt64
/-- streams 0..n-1 of φ's seed, 1,344 bytes each are read -/
def sq (s : ByteArray) (n : Nat) : M (Nat → ByteArray) := do
  let a := (← (List.range n).mapM fun u => eff (.ask 11 0 0 u (.rd s 0) {})).toArray
  return fun u => (a[u]?).elim .empty fun c => c.co.half 0 ++ c.co.half 1 ++ c.co.half 2
def send (k : Nat) : M ByteArray := do let b ← getB k; absorb b; return b
def fd : M D4 := do let b := (← get).img; hash 8 0 0 0 (← gtree 7 b) { l.a := b.size.toUInt64 }
/-- the chain of the layer in hand starts; pre = the bits read so far -/
def begin (pre : ByteArray) : M Unit := do
  let c ← get; eff (.part ((c.ly + 1) % c.par.ly.size)); let e := D4.rd c.ep 0
  let sid ← eff (.start (← fd) ⟨← gtree 6 c.list, ⟨(c.list.size / 32 % 4294967296 + 4294967296 * c.fmt).toUInt64, e.a, e.b, e.c⟩, e.d, 0, 0⟩)
  set { c with sid }
  if c.table.size ≠ 0 then nameTree 246 c.table (c.table.size / 32)
  absorb pre
/-- a draw; thr = 0: not ground -/
def chal (kind : String) (thr : Nat := 0) (gx : Nat := 1) : M Xof := do
  let c ← get; let v := c.par.g.i "V"; let e := 2 ^ 64 / thr
  let w ← if e > 2 ^ (v - 1) then do pure ((← golomb (max 1 ((e * gx * 693 / 1000 + 2 ^ (v - 1)) >>> v))) <<< v, 2 ^ v) else pure (0, 64 * e + 64)
  Co.xof <$> eff (.draw s!"L{c.ly}.{kind}" thr w.1 w.2)
/-- a draw with nu roots in a field of s bits -/
def chalF (kind : String) (s nu : Nat) : M Xof := do
  let lam := (← get).par.g.i "lam"; need (lam ≤ 60 + s ∧ 0 < nu) "field too small"; let t := 15 * 2 ^ (60 + s - lam) / nu
  need (0 < t) "field too small"; chal kind (if t < 2 ^ 64 then t else 0)
/-- kinds 2 column, 3 node, 4 word, 5 cap, 6 dummy -/
def ktag (kind j i : Nat) : M UInt64 := do
  let c ← get; need (j < 1024 ∧ i < 2 ^ 32) "tag range"
  return (0x9F <<< 56 + c.fmt <<< 52 + c.ly <<< 50 + j <<< 40 + (64 + 16 * c.ly + kind) <<< 32 + i).toUInt64
def addJob (j : Job) : M Nat := modifyGet fun c => (c.jobs.size, { c with jobs := c.jobs.push { j with sp := c.par.ly[c.ly]!.i "fr" = 1 } })
/-- a digest less z zero bits, named by the tag of its last call -/
def dig (j : Job) (z : Nat) : M Job := do
  let c ← get; let h := min (c.par.ly[c.ly + 1]!.i "ht") 1; let n := 24 * min z 1; let j := { j with fz := n * (1 - h), pn := n * h, sp := (← lp).i "fr" = 1 }
  let d := ((← getB (256 - z)) ++ zeros 4).extract 0 32; let t := j.tg + ((j.nb - 1) <<< 40).toUInt64; name (.rd d 0) (t >>> 32) t 1
  return { j with dig := d }
/-- a hidden word; gives its job -/
def hide (k : Nat) : M Nat := do
  let tg ← ktag 4 0 ((← modifyGet fun c => (c.mi, { c with mi := c.mi + 1 })) <<< 24); addJob (← dig { bits := k, tg } ((← lp).i "dz"))
structure Msg where (job : Option Nat) (e : Array F) deriving Inhabited
/-- n elements of s bits: hidden if more than 3 on a hidden layer -/
def post (n s : Nat) (clear : Bool := false) : M Msg := do
  if !(← term) ∧ !clear ∧ 3 < n then return ⟨some (← hide (n * s)), #[]⟩
  let b ← send (n * s); return ⟨none, (Array.range n).map fun i => bitsF b (i * s) s⟩
end TerminalVerifier
