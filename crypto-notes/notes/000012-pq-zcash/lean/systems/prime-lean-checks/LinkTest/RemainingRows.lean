import LinkTest.SmallCircuit
/-! The remaining rows. -/
namespace PrimeDesign.CircuitLink
variable (X : Ctx)
def here : G Nat := fun s k => k s s
def isInt (x : Dv) : G Unit := eqd X x (int x.a)
def lec (a : Form) (c : K) : G Unit := le X a (X.k c)
def h1 (t : Tag) (l : List Dv) : G Dv := do pure (← hh X t (l.map some)).2
def EM : K := 0xfffff
def MX : K := 2100000000000000
def HF.hd (x : HF) : List Dv := [⟨x.t, x.i, x.j, x.k⟩, x.a, x.b, x.c, x.d, x.e]
def outs (l : List (Form × Dv × Dv × Dv)) : List Dv := l.map (·.2.2.2)
/-- Up to n path steps above x: their count and the node reached. -/
def up (t : Tag) (x : Dv) (n : Nat) : G (Form × Dv) := do let p ← climb X t x n; let u ← unary X n; pure (numF (hot u), ← pick X u (x :: outs p))
def place : G (Dv × Dv) := do let c ← chunk X; let u ← unary X 15; pure (← pick X u c.1, c.2)
def mem (k : Kind) : G (Dv × Dv) := do let p ← place X; let r ← up X .nd p.2 9; pure (p.1, ← h1 X .list [⟨X.k (lo k.w + 1), r.1, [], []⟩, r.2])
def lone (k : Kind) : G Sm := do let s ← sums X k; let e := X.cw (eps X.z k); eqd X s.D e; eqd X s.L e; eqd X s.R e; pure s
def left (l : HF) : G Sm := do let s ← sums X .act; let e := X.cw (eps X.z .act); eqd X s.D e; eqd X s.L l.c; eqd X s.R e; pure s
def both (l r : HF) : G Sm := do let s ← sums X .act; eqd X s.D (X.cw (eps X.z .act)); eqd X s.L l.c; eqd X s.R r.c; extra X s []; pure s
structure Nt where (ak nk rcm psi pk cm mky : Dv) (v : Form)
def note : G Nt := do
  let q ← hh X .pk [none, none]; let t ← hh X .cm [none, some q.2, none, none]; isInt X t.1[2]!; lec X t.1[2]!.a MX; nzd X t.2
  pure ⟨q.1[0]!, q.1[1]!, t.1[0]!, t.1[3]!, q.2, t.2, ← h1 X .mk [t.1[0]!, q.1[1]!, t.2], t.1[2]!.a⟩
/-- A hint: the integer in the second word of the next such call. -/
def peek (t : Tag) (l : List (Option Dv)) : G Form := do let p ← here; let q ← hh X t l; seek p; pure q.1[1]!.a
def nfs (mk : Dv) (e : Form) : G (Dv × Dv) := do let f ← plus X e (X.k 1); lec X e (EM - 1); pure (← h1 X .nf [mk, int e], ← h1 X .nf [mk, int f])
def spendG (id ak p q : Dv) : G Dv := do let al ← hh X .sp [none, some id]; dg X (← h1 X .rk [al.2, ak]) none p q
/-- d, rcm, pk, v of an output. -/
def output : G (Dv × Dv × Dv × Form) := do
  let t ← hh X .ou (.replicate 4 none); isInt X t.1[3]!; let rk ← hh X .rk [some t.2, none]; let c ← hh X .cm [some t.1[1]!, some t.1[2]!, some t.1[3]!, none]
  pure (← dg X rk.2 c.1[3]! c.2 (← h1 X .pad [t.1[1]!, t.1[2]!, t.1[3]!, rk.2]), t.1[1]!, t.1[2]!, t.1[3]!.a)
/-- f, the fee note's worth, vBal + MAX. -/
def feeG : G (Dv × Form × Form) := do
  let q ← hh X .fb [none, none]; let a ← hh X .fm [none, some q.2]; let fcw ← hh X .fcw [some a.2, none]; let g ← hh X .cg [some q.1[1]!, none]
  let cm ← hh X .cm [some g.2, some q.1[0]!, none, none]; let f ← hh X .fee [some fcw.2, none, some cm.2, none, some g.1[1]!, some cm.1[3]!]
  eqd X a.1[0]! ⟨a.1[0]!.a, a.1[0]!.b, a.1[0]!.c, []⟩; isInt X g.1[1]!; isInt X f.1[1]!; isInt X f.1[3]!; nzd X cm.2; le X g.1[1]!.a a.1[0]!.c; lec X a.1[0]!.c EM
  le X f.1[1]!.a a.1[0]!.b; le X a.1[0]!.b a.1[0]!.a; lec X a.1[0]!.a MX
  eqd X cm.1[2]! (int (← minus X a.1[0]!.a f.1[1]!.a)); let u ← plus X f.1[3]!.a (X.k MX); lec X u (2 * MX); pure (f.2, a.1[0]!.a, u)
def net (l : HF) (t : Form) : G Unit := do let a ← alu X l.i (X.k MX) []; eq1 X a.1 t; eq1 X (← band X (← alu X l.j [] a.2).1 (X.k 255)) []
def oneChunk (k : Kind) (l : List Dv) : G Dv := do h1 X .list [int (X.k (lo k.w + 1)), ← h1 X .ch (l ++ .replicate (16 - l.length) d0)]
def twoOut : G (List Dv × Form) := do
  let a ← output X; lec X a.2.2.2 MX; let b ← output X; lec X b.2.2.2 MX; let f ← feeG X
  pure ([a.1, b.1, f.1], ← plus X (← plus X a.2.2.2 b.2.2.2) (← plus X f.2.2 f.2.1))
def chainJoinG (s t : Dv) : Nat → G (List (Dv × Dv))
  | 0 => pure [(s, t)]
  | n + 1 => do let q ← hh X .sq [some s, none]; pure ((s, t) :: (← chainJoinG q.2 (← h1 X .sq [t, q.1[1]!]) n))
def bindG (mk s : Dv) (e : Form) : Nat → G (List (Dv × Form))
  | 0 => pure [(s, e)]
  | n + 1 => do let t ← h1 X .sq [s, ← h1 X .nf [mk, int e]]; pure ((s, e) :: (← bindG mk t (← plus X e (X.k 1)) n))
def key2 (b : Form) (s t : Tag) : Dv := let u := X.z.cv (tags.idxOf s); let v := u ^^^ X.z.cv (tags.idxOf t)
  (X.cw u).add ⟨scl (v.extractLsb' 0 64) b, scl (v.extractLsb' 64 64) b, scl (v.extractLsb' 128 64) b, scl (v.extractLsb' 192 64) b⟩
/-- Links under their live bits: cursors below, gated roots. -/
def linksG (avk m cur : Dv) : List Form → G (List (Dv × Dv))
  | [] => pure []
  | lv :: l => do
    let p ← here; let c ← hh X .c [none, none, none]; let k := c.1[1]!.a; isInt X c.1[1]!; chk (X.bit k); seek p
    let au ← hh X .ak [some avk, none]; let x ← hs X (key2 X k .rk .fcw) [none, some au.2]; eqd X x.2 c.1[2]!
    let rt ← hs X (key2 X k .au .af) [some x.2, some m]; dot0 X [(lv, c.2.add cur)]
    pure ((c.1[0]!, ← by1 X lv rt.2) :: (← linksG avk m c.1[0]! l))
def joinG (l r : HF) : G Sm := do
  let s ← both X l r; eqd X r.d d0; let f := fun a b c => alu X a (add b (X.k (-1))) c
  eq1 X (← f l.d.d r.e.d (← f l.d.c r.e.c (← f l.d.b r.e.b (← f l.d.a r.e.a (X.k 1)).2).2).2).2 []; pure s
def oldIn (s : HF) : G (Dv × Form) := do let n ← note X; eqd X n.cm s.c; let f ← nfs X n.mky s.i; pure (← spendG X n.cm n.ak f.1 f.2, n.v)
/-- x < u as little-endian numbers. -/
def less4 (x u : Dv) : G Unit := do let f := fun a b c => alu X a (add b (X.k (-1))) c; eq1 X (← f x.d u.d (← f x.c u.c (← f x.b u.b (← f x.a u.a (X.k 1)).2).2).2).2 []
def notEm (x : Dv) : G Unit := nzd X (x.add (X.cw (hx X.z .em [0])))
/-- The root exactly 20 levels above x. -/
def above (x : Dv) : G Dv := do
  notEm X x; let q ← hh X .ys [none, none]; eqd X (q.1[0]!.add (← gate X (q.1[0]!.add q.1[1]!)).2) x; pure ((outs (← climb X .ys q.2 19)).getLastD d0)
structure Lk where (z z' root lo hi : Dv) (e n : Form)
def fileLeaf : G (Dv × Dv × Dv) := do let q ← hh X .yl [none, none]; pure (q.1[0]!, q.1[1]!, (← up X .yf q.2 29).2)
/-- A leaf of the file of e, with n = e + 1 (mod 2^64; the range is the caller's). -/
def look : G Lk := do
  let q ← fileLeaf X; let t ← hh X .ez [none, none, some q.2.2, none]; isInt X t.1[1]!; let n ← plus X t.1[1]!.a (X.k 1)
  pure ⟨q.1, q.2.1, q.2.2, t.1[3]!, ← h1 X .ep [t.2, int n], t.1[1]!.a, n⟩
def gap (x : Dv) (k : Lk) : G Unit := do less4 X k.z x; less4 X x k.z'
variable (l r o : HF)
def rangeOut (x : Dv) : G Unit := out X o ⟨X.k 17, [], [], [], d0, d0, x, d0, d0⟩
def rangeStart : G Unit := do rangeOut X o (← h1 X .rl l.hd)
def rangeJoin : G Unit := do rangeOut X o (← h1 X .rn [l.c, r.c])
def rangeSub : G Unit := do let q ← hh X .rn [none, none]; eqd X q.2 l.c; rangeOut X o (q.1[0]!.add (← gate X (q.1[0]!.add q.1[1]!)).2)
def rangeOpen : G Unit := do eqd X (← up X .rn (← h1 X .rl o.hd) 40).2 l.c
def clearJoin : G Unit := do
  eqd X l.b r.a; eq1 X l.j r.i; let p ← chainJoinG X (← h1 X .s0 [int r.i]) l.c 169; let u ← unary X 169
  eqd X (← pick X u (p.map (·.1))) r.c; eq1 X (← plus X r.i (numF (hot u))) r.j; out X o ⟨X.k 8, l.i, r.j, [], l.a, r.b, ← pick X u (p.map (·.2)), d0, d0⟩
def noteStart : G Unit := do let n ← note X; out X o ⟨X.k 9, [], n.v, [], n.cm, n.cm, n.pk, n.mky, d0⟩
def bindRow : G Unit := do
  let p ← bindG X r.d (← h1 X .s0 [int l.i]) l.i 169; let u ← unary X 169
  eqd X (← pick X u (p.map (·.1))) l.c; eq1 X (← pick1 X ((hot u).zip (p.map (·.2)))) l.j; out X o ⟨X.k 10, l.i, l.j, r.i, l.a, l.b, r.a, r.b, d0⟩
def lvOut (e : Form) (a id : Dv) : G Unit := out X o ⟨X.k 11, e, [], [], d0, a, id, d0, d0⟩
def lvOpen : G Unit := do let m ← mem X .tg; eqd X m.1 l.b; let q ← hh X .st [none, some (int o.i), some m.2]; lec X o.i EM; lvOut X o o.i q.2 l.a
def lvExtend : G Unit := do eqd X l.b r.a; eq1 X l.i r.i; eqd X l.c r.c; lvOut X o r.j r.b l.c
def lvCross : G Unit := do eq1 X r.j (← plus X r.i (X.k 1)); eqd X (← h1 X .ep [l.b, int r.j]) r.b; eq1 X l.i r.i; eqd X l.c r.c; lvOut X o r.j r.b l.c
def spendAttach : G Unit := do eqd X l.c r.a; lec X r.j MX; let f ← nfs X r.d l.i; out X o ⟨X.k 12, r.j, [], [], f.1, l.b, l.c, r.c, f.2⟩
def outputAttach : G Unit := do lec X o.i MX; eq1 X o.t (X.k 13)
def actOut (i j : Form) (a A : Dv) : G Unit := out X o ⟨X.k 14, i, j, [], d0, a, A, d0, d0⟩
def bunOut (a A z : Dv) : G Unit := out X o ⟨X.k 18, [], [], [], d0, a, A, z, d0⟩
def stampOut (a Y : Dv) : G Unit := out X o ⟨X.k 15, [], [], [], d0, a, Y, d0, d0⟩
def outputRoot : G Unit := do
  let s ← lone X .act; let d ← output X; eqd X d.2.1 l.a; eqd X d.2.2.1 l.b; eq1 X d.2.2.2 l.i; extra X s [d.1]
  let a ← alu X [] (add l.i (X.k (-1))) (X.k 1); actOut X o a.1 (scl 255 (add a.2 (X.k 1))) o.b s.Y
def actSum : G Unit := do let s ← both X l r; eqd X l.b r.b; let a ← alu X l.i r.i []; actOut X o a.1 (← band X (← alu X l.j r.j a.2).1 (X.k 255)) l.b s.Y
def feeJoin : G Unit := do let s ← left X l; let f ← feeG X; extra X s [f.1]; net X l (← plus X f.2.2 f.2.1); bunOut X o l.b s.Y d0
def feeStart : G Unit := do let s ← lone X .act; let f ← feeG X; extra X s [f.1]; eq1 X f.2.1 []; eq1 X f.2.2 (X.k MX); bunOut X o o.b s.Y d0
def authWalk : G Unit := do
  let s ← left X l; let q ← hh X .sg (.replicate 4 none); isInt X q.1[3]!; let s1 ← h1 X .wk [q.1[0]!, q.1[1]!, q.1[2]!]
  eqd X (q.2.add (← gate X (q.2.add s1)).2) l.d
  let u ← unary X 4; let p ← linksG X q.1[0]! q.1[1]! q.1[2]! (X.k 1 :: (u.take 4).map (add · (X.k 1))); extra X s (p.map (·.2))
  let t ← pick X u (p.map (·.1)); let w ← h1 X .wk [q.1[0]!, q.1[1]!, t]; let c := t.add (X.cw (hx X.z .c0 [0]))
  let g ← gate X c; eqd X g.2 d0; nzIf X c (add g.1 (X.k 1)); out X o ⟨X.k 16, [], [], [], d0, d0, s.Y, ← by1 X (add g.1 (X.k 1)) w, l.e⟩
def authJoin : G Unit := do bunOut X o l.b (← joinG X l r).Y r.e
def closeRow : G Unit := do let s ← lone X .wd; extra X s [← h1 X .wd [l.c]]; stampOut X o l.b s.Y
def gather1 : G Unit := do let s ← sums X .wd; eqd X s.L l.c; eqd X s.R (X.cw (eps X.z .wd)); extra X s []; stampOut X o l.b s.Y
def joinClose : G Unit := do let s ← joinG X l r; stampOut X o l.b (← oneChunk X .wd [← h1 X .wd [s.Y]])
def spendTwo : G Unit := do eqd X l.b r.b; let a ← oldIn X l; let b ← oldIn X r; actOut X o (← plus X (← plus X [] a.2) b.2) [] l.b (← oneChunk X .act [a.1, b.1])
def fileOpen : G Unit := do
  let k ← look X; lec X k.e (EM - 1); let s ← hh X .sq [some (← h1 X .s0 [int k.e]), none]; gap X s.1[1]! k
  out X o ⟨X.k 8, k.e, ← plus X k.e (X.k 1), [], k.lo, k.hi, s.2, d0, d0⟩
def fileNext : G Unit := do
  let k ← look X; lec X k.e (EM - 1); eqd X k.lo l.b; eq1 X k.e l.j; let s ← hh X .sq [some l.c, none]; gap X s.1[1]! k
  out X o ⟨X.k 8, l.i, ← plus X k.e (X.k 1), [], l.a, k.hi, s.2, d0, d0⟩
def fileMember : G Unit := do
  let k ← look X; lec X k.e (EM - 1); eqd X k.z l.d; eqd X k.lo l.a; eq1 X k.e l.i; eqd X k.hi l.b; eq1 X (← plus X l.i (X.k 1)) l.j; lvOut X o l.j l.b l.c
def r0 (f : Ctx → HF → G Unit) : Rule := ⟨0, 0, fun X _ _ o => f X o⟩
def r1 (t : K) (f : Ctx → HF → HF → G Unit) : Rule := ⟨t, 0, fun X l _ o => f X l o⟩
end PrimeDesign.CircuitLink
