import Validator.ValidatorParts.LogForm
import Std.Data.HashSet
import Std.Data.HashMap
import Std.Data.ExtHashSet
import Std.Data.ExtHashMap
/-! The ledger part of the validator, stage 1: state, the checks by ids, statements, lists. -/
namespace ByteValidator
/-- The steps (K, type) of each branch. -/
structure Net where
  steps : List (List (Nat × Str))
def test (p : Prop) [Decidable p] : Option Unit := if p then some () else none
/-! Trees -/
def up (t h : Nat) (pad : Str) : List Str → List Str
  | a :: b :: l => H (two t (h + 1) a b) :: up t h pad l
  | [a] => [H (two t (h + 1) a pad)]
  | [] => []
def ups (t : Nat) (pad : Nat → Str) (xs : List Str) : Nat → List Str
  | 0 => xs
  | h + 1 => up t h (pad h) (ups t pad xs h)
def emp : Nat → Str
  | 0 => zero 64
  | d + 1 => let x := emp d; H (two 23 (d + 1) x x)
def empT : List Str := (List.range 41).map emp
def padT : List Str := (List.range 29).map padN
/-- The root over node z at place t of height h, and the left siblings for place t + 1. -/
def rise : Nat → Nat → Str → List Str → Str × List Str
  | _, _, z, [] => (z, [])
  | h, t, z, f :: fr => if t % 2 = 1 then let r := rise (h + 1) (t / 2) (H (two 23 (h + 1) f z)) fr; (r.1, f :: r.2)
      else let r := rise (h + 1) (t / 2) (H (two 23 (h + 1) z (empT.getD h []))) fr; (r.1, z :: r.2)
def fls : Nat → List Nat → List Str
  | 0, _ => []
  | n + 1, k => let y := fun i => le 32 (k.getD i (2 ^ 256 - 1)); H (frame 24 0 (y 0 ++ y 1 ++ y 2 ++ y 3)) :: fls n (k.drop 3)
/-- The record of file f with sorted names k. -/
def record (f : Nat) (k : List Nat) : Str :=
  let tops := ups 25 (padT.getD · []) (fls (k.length / 3 + 1) (0 :: k)) 19
  let rt := (List.range 9).foldl (fun x h => up 25 (19 + h) (padT.getD (19 + h) []) x) tops
  le 4 f ++ [1, 19] ++ le 2 tops.length ++ (zf 128 (zero 64 ++ rt.flatten)).take 128 ++ tops.flatten
/-! The part of a form, with rt and zid, that nx digests. -/
structure Core where
  (n R l ex fee : Nat)
  vbal : Int
  (bd tp rt zid : Str)
  (as cms ll nf : List Str)
  deriving DecidableEq, Inhabited
def chunks (w : Nat) : Nat → Str → List Str
  | 0, _ => []
  | n + 1, s => s.take w :: chunks w n (s.drop w)
def idsOf (tp : Str) : List Str := chunks 38 (tp.getD 1 0).1 (tp.drop 2)
variable (c : Cfg) (net : Net) (g : Log)
/-- The number of the branch named bd. -/
def Cfg.no (bd : Str) : Nat := (c.b0 :: c.brs).findIdx (·.bd = bd)
namespace Core
variable (k : Core)
def vb : Str := le 8 (k.vbal % 2 ^ 64).toNat
def enc : Str := ([le 4 (k.n + 65536 * k.R), le 4 k.l, le 4 k.ex, k.bd, k.vb, le 8 k.fee, le 2 k.tp.length, k.tp] ++ k.as ++ k.cms.tail ++
  k.ll ++ k.cms.take 1 ++ k.nf ++ [k.rt, k.zid]).flatten
def dec : Rd Core := do
  let n ← num 0 2; let R ← num 0 2; let l ← num 0 4; let ex ← num 0 4; let bd ← get 0 32; let v ← num 0 8; let fee ← num 0 8
  let tp ← get 0 (← num 0 2); let as ← many (get 0 32) ((n + 1) / 2); let cm ← many (get 0 62) (n - 1); let ll ← many (get 0 36) n
  let c0 ← get 0 62; let nf ← many (get 0 32) (if c.pb l then 2 * n else n)
  return ⟨n, R, l, ex, fee, if v < 2 ^ 63 then v else v - 2 ^ 64, bd, tp, ← get 0 64, ← get 0 32, as, c0 :: cm, ll, nf⟩
def m : Str := let d := ([zf 32 c.pid, k.bd, le 4 (k.n + 65536 * k.R), k.vb, fmd (2 ^ 38 + k.tp.length) (le 8 k.ex ++ k.tp)] ++ k.as ++
  k.cms.tail ++ k.ll.map (·.drop 4)).flatten; (H (frame 16 d.length d)).take 32
def A : Str := H (bn k.as.length k.as.flatten)
/-- The statement of group g, given m and A. -/
def grp (m A pre : Str) (recs : List Str) (nx nr : Str) (g : Nat) : Stmt :=
  let e := c.ix k.l; let p := (c.pb k.l).toNat; let b := c.no k.bd; let st := net.steps.getD b []
  let s := st.findIdx (e ≤ ·.1); let z := st.getD s (0, [])
  let al := (H (bn (2 ^ 39 + g) A)).take 32
  let nf := fun d j => if p < d then zero 32 else if 2 * g + j < k.n then k.nf.getD (d * k.n + (2 * g + j)) [] else name (H (dmc c (zero 32) (e + d)))
  let cm := fun j => match k.cms[2 * g + j]? with | some y => y | none => (H (cmc c [] al 1 0)).take 62
  ⟨z.1, e, p, k.l, k.n, g, if g = 0 then k.fee else 0, if g = 0 then k.vbal.toNat else 0, if g = 0 then (-k.vbal).toNat else 0, k.R, s, b,
    c.pid, m, k.as.getD g [], idw (idsOf k.tp), al, k.as.getD (prev k.n g) [], z.2, nx, nr, nf 0 0, nf 0 1, nf 1 0, nf 1 1, cm 0, cm 1, k.rt, k.zid,
    recs, [], [], pre, []⟩
end Core
def coreOf (pre : Str) : Core := ((Core.dec c).run' [pre]).getD default
def stmtOf (pre : Str) (recs : List Str) (nx nr : Str) (g : Nat) : Stmt := let k := coreOf c pre; k.grp c net (k.m c) k.A pre recs nx nr g
/-- x is a function of what nx and nr digest, but for its stubs. -/
def Bound (x : Stmt) : Prop := ∃ p q, dig g 1 rNx x.pre = some (x.nx, p) ∧ nrOf g c.pid x.recs.reverse = some (x.nr, q) ∧ x.deps = p ++ q ∧
  x = {stmtOf c net x.pre x.recs x.nx x.nr x.g with stub := x.stub, as := x.as, deps := x.deps}
/-! State -/
/-- After some files: their records, nr with its points, the chain of names, the names in the last. -/
structure FS where
  recs : List Str
  nr : Str × List Pt
  fw : Str
  N : Nat
/-- Held clear coins, and their sum. -/
abbrev Purse := Std.ExtHashMap Str Nat × Nat
abbrev NSet := Std.ExtHashSet (Nat × Option Str)
/-- Pruned: mints not yet born, names that a form may still meet, this era's names by block and anchors (newest first), held coins. -/
structure LS where
  len : Nat
  ms : List Mint
  names : NSet
  cur : List (List Str)
  fr : List Str
  anc : List (Str × Str)
  files : Array FS
  purse : Purse
  pool : Int
def rZ : List Str := ["c.zl", "c.zn", "c.zf", "c.zt"].map role
def zc (r pl : Nat) (d : Str) : Option Str := (dig g 2 (rZ.getD r []) (le 8 pl ++ d) 40).map (·.1)
def zid (l : Nat) (lw fw : Str) : Option Str := (zc g 3 (min l (2 ^ 25)) (lw ++ fw)).map (·.take 32)
def FS.add (F : FS) (r fw : Str) (N : Nat) : Option FS := if r.length ≠ 136 + 64 * ntops r then none else (nrStep g F.recs.length r F.nr).map fun z => ⟨F.recs ++ [r], z, fw, N⟩
def zf2 (f : Nat) : Nat → Str → List Nat → Option Str
  | i, w, a :: b :: l => (zc g 2 (f * 2 ^ 32 + i) (w ++ le 32 a ++ le 32 b)).bind fun w => zf2 f (i + 2) w l
  | i, w, [a] => zc g 2 (f * 2 ^ 32 + i) (w ++ le 32 a)
  | _, w, [] => some w
def FS.close (F : FS) (f : Nat) (k : List Nat) : Option FS := do
  F.add g (record f k) (← zf2 g f 0 (← zc g 1 f (F.fw ++ le 8 k.length)) k) k.length
def push (a : Array FS) (f : FS → Option FS) : Option (Array FS) := (a.back?.bind f).map a.push
def once {α : Type} [BEq α] [Hashable α] (S : Std.HashSet α) (i : α) : Option (Std.HashSet α) := if S.contains i then none else some (S.insert i)
def make1 (M : Purse) (z : Str × Nat) : Option Purse := if M.1.contains z.1 then none else some (M.1.insert z.1 z.2, M.2 + z.2)
def take1 (M : Purse) (i : Str) : Option Purse := M.1[i]?.map fun v => (M.1.erase i, M.2 - v)
/-- The txid hashed once. -/
def Move.coins' (m : Move) (y : Nat) : List (Str × Nat) := let h := (H (m.calls.headD [])).take 32; let d := le 4 (if m.ids = [] then y else 0)
  m.out.zipIdx.map fun z => (h ++ le 2 z.2 ++ d, val (z.1.take 8))
@[csimp] theorem Move.coins_eq : @Move.coins = @Move.coins' := rfl
def move1 (M : Purse) (m : Nat × Move) : Option Purse := (m.2.ids.foldlM take1 M).bind ((m.2.coins m.1).foldlM make1 ·)
def made (l : List (Nat × Move)) : List Str := l.flatMap fun m => (m.2.coins m.1).map (·.1)
def files0 : Option (Array FS) := let w := zf 40 c.pid
  (nrOf g c.pid []).map fun z => #[⟨[], z, w, 0⟩]
def LS.init : Option LS := do
  test c.Ok
  return ⟨0, [], ∅, [], (List.range' 15 25).map emp, [(emp 40, zf 40 c.pid)], ← files0 c g, (∅, 0), 0⟩
/-- What the definitions of the statement do not read of a form. -/
structure Ext where
  R : Nat
  (tp ev sig stubs : Str)
  ll : List Str
def ext (f : Form) : Rd Ext := do
  let C := (f.n + 1) / 2; let R := if f.w / 2 ^ 66 % 4 = 3 then f.x / 4096 + 1 else min C (c.br f.t).rs
  let (tp, ev, sig) ← if f.tl = 0 then pure ([], [], []) else do
    let ro ← num 7 1; let k ← num 7 1; let i ← get 7 (38 * k); let o ← num 7 1; let u ← get 7 (52 * o)
    pure (le 1 ro ++ le 1 k ++ i ++ le 1 o ++ u, ← get 7 ((if ro = 1 then 164 else if ro = 0 then 0 else 64) + 64 * k), ← get 11 (if ro = 2 then 17088 else 0))
  let ll ← f.pl.mapM fun x => do let tl ← get 5 (min 20 x); let r ← get 6 (x - 20); pure (le 4 x ++ fmd x (r ++ tl))
  return ⟨R, tp, ev, sig, ← get 8 (420 * ((C + 7) / 8) + 180 * R), ll⟩
def Stmt.Fit0 (x : Stmt) : Prop := ({x with recs := [], e := 0} : Stmt).Fits ∧ x.e ≤ x.K
instance (x : Stmt) : Decidable x.Fit0 := by unfold Stmt.Fit0; infer_instance
def mine (s : LS) (f : Form) (x : Ext) : Option Mined := do
  test (f.Ok c ∧ f.t = s.len ∧ f.t < 2 ^ 25)
  let an ← s.anc[f.t - f.l]?
  let F ← s.files[c.ix f.l]?
  let z ← zid g f.l an.2 F.fw
  let k : Core := ⟨f.n, x.R, f.l, f.ex, f.fee, f.vbal, (c.br f.t).bd, x.tp, an.1, z, f.as, f.cms, x.ll, f.nf⟩
  let pre := k.enc
  let y ← dig g 1 rNx pre
  let m := k.m c; let A := k.A; let C := (f.n + 1) / 2; let deps := y.2 ++ F.nr.2
  let sb := chunks 420 ((C + 7) / 8) x.stubs; let ap := chunks 180 x.R (x.stubs.drop (420 * ((C + 7) / 8)))
  let st : List Stmt := (List.range C).map fun i => {k.grp c net m A pre F.recs y.1 F.nr.1 i with stub := sb.getD (i / 8) [], as := ap.getD i [], deps := deps}
  test (coreOf c pre = k)
  test (∀ x ∈ st, x.Fit0)
  test ((∀ i ∈ idsOf x.tp, i.length = 38) ∧ (f.vbal < 0 → idsOf x.tp ≠ []))
  return ⟨f, idsOf x.tp, st⟩
def mines (s : LS) : List Form → List Ext → Option (List Mined)
  | [], _ => some []
  | f :: fs, x :: xs => (mine c net g s f x).bind fun y => (mines s fs xs).map (y :: ·)
  | _, [] => none
def file1 (S : NSet) (b : Slot) : Option NSet :=
  if S.contains (b.e, b.nf0) || S.contains (b.e + 1, b.nf1) then none else some (S.insert (c.era b.t, b.filed c))
/-- Names of era e are kept below height (e + 1) E + lag + life - 1. -/
def live (t e : Nat) : Bool := t + 1 < (e + 1) * c.E + c.lag + c.life
def prune (t : Nat) (S : NSet) : NSet := if (t + 1) % c.E = (c.lag + c.life) % c.E then S.filter (live c t ·.1) else S
/-- Append the leaves of block t to the tree and the chain of leaves. -/
def grow (born : List Str) (t : Nat) (fr : List Str) (an : Str × Str) : Option (List Str × Str × Str) := if 2 ^ 25 ≤ t then some (fr, an) else do
  let lv := born.map (wd · (c.era t))
  let r := rise 15 t ((ups 23 (empT.getD · []) lv 15).getD 0 (empT.getD 15 [])) fr
  return (r.2, r.1, ← lv.zipIdx.foldlM (fun w z => zc g 0 (t * 2 ^ 15 + z.2) (w ++ z.1)) an.2)
def shut (cur : List (List Str)) (t : Nat) (a : Array FS) : Option (Array FS) :=
  if (t + 1) % c.E = 0 ∧ c.era t < 1023 then push a (·.close g (c.era t) (cur.reverse.flatten.map val).mergeSort) else some a
/-- x in base 128, low digits first, in at most f bytes; the log of stage 1 (lists of numbers of contents, and the seals) is checked canonical against it. -/
def lebE : Nat → Nat → Str
  | 0, _ => []
  | f + 1, x => if x < 128 then le 1 x else le 1 (x % 128 + 128) ++ lebE f (x / 128)
def cut {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | n :: ns, l => l.take n :: cut ns (l.drop n)
def rlog : Rd (List (List Nat × Str)) := fun s => (do
  let ns ← leb 9 5; let _ ← get 9 2; let od ← many (num 9 2) (← leb 9 5); let _ ← get 9 1
  let cs ← many (do let n ← leb 9 5; let _ ← get 9 (if n = 0 then 0 else (lebE 5 n).length); pure n) ns
  let id := List.range (min cs.sum 65536)
  let sl ← many (leb 10 5 >>= get 10) ns
  if ns < 256 ∧ od ≠ id ∧ (od = [] ∨ od.length = cs.sum) ∧ cs.sum ≤ 65536 ∧ s.getD 10 [] = sl.flatMap (fun x => lebE 5 x.length ++ x) ∧
      s.getD 9 [] = lebE 5 ns ++ [0, 0] ++ lebE 5 od.length ++ od.flatMap (le 2) ++ [0] ++ cs.flatMap fun n => lebE 5 n ++ lebE 5 n then
    pure ((cut cs (if od = [] then id else od)).zip sl) else failure : Rd _) s
/-- Each content lies in exactly one list. -/
def cover (xs : Array Stmt) (ls : List (List Nat × Str)) : Option (List (List Stmt × Str)) := do
  let S ← (ls.flatMap (·.1)).foldlM once ∅
  test (S.size = xs.size ∧ ∀ i < xs.size, S.contains i)
  return ls.map fun l => (l.1.map (xs[·]!), l.2)
/-- The txid of a form with inputs names them. -/
def Move.Ok (m : Move) : Prop := m.ids ≠ [] → let tx := m.calls.headD []; let x := m.calls.getD 1 []
  m.calls = [tx, x] ∧ (tx.drop 76).take 32 = (H x).take 32 ∧ m.ids = idsOf (x.drop 8)
instance Move.dec (m : Move) : Decidable m.Ok := by unfold Move.Ok; infer_instance
def part (u : List Str) (tx : List (Form × Signed)) : Str := (u.getD 11 []).drop (17088 * tx.countP (·.2.tp.head? = some 2))
/-- y is the word of block t, d what the pool gains. -/
def gain (e : Int) (t : Nat) (y : Str) (d : Int) : Option Int := do
  test (y = c.word t ∧ 0 ≤ e + d)
  return e + d
/-- Below the stop; a mint or deposit is born where it can move. -/
abbrev InTime (t : Nat) (ms : List Mint) (fs : List Form) : Prop :=
  t < c.stop ∧ (ms.length ≠ 0 → c.Open (c.br t) (t + c.delay + 1)) ∧ ∀ f ∈ fs, f.vbal < 0 → c.Open (c.br t) (t + 1)
/-- Only held ids are taken, none is made, none twice in a block; the block adds no more than the pool pays out, and the subsidy. -/
def spend (s : LS) (y : Str) (l : List (Nat × Move)) (ms : List Mint) (fs : List Form) : Option (Purse × Int) := do
  let a : Nat := (ms.map (·.v)).sum; let d := (fs.map fun x => x.vbal + (x.fee : Int)).sum
  let M ← l.foldlM move1 s.purse
  let _ ← (made l).foldlM once ∅
  test (s.len + 1 < 2 ^ 32 ∧ ∀ m ∈ l, m.1 = s.len + 1 ∧ m.2.Ok)
  test (InTime c s.len ms fs)
  let e ← gain c s.pool s.len y (a - d)
  test (((M.2 + a : Nat) : Int) ≤ (s.purse.2 + (c.br s.len).sub : Nat) + d)
  return (M, e)
deriving instance DecidableEq for Form
instance Signed.dec (s : Signed) : Decidable s.Fits := by unfold Signed.Fits; infer_instance
/-- The statements carry the txid, id and anchor of the signed data; expiry. -/
def signsB : List Mined → List (Form × Signed) → Bool
  | [], [] => true
  | y :: ys, z :: tx => let m := z.2.m; let i := z.2.id
    ((z.2.Fits ∧ z.2.as = z.1.as ∧ ¬ (0 < z.2.ex ∧ z.2.ex < z.1.t)) ∧ y.f = z.1) && y.st.all (fun x => x.m = m ∧ x.id = i ∧ x.l = z.1.l) && signsB ys tx
  | _, _ => false
structure Blk where
  br : Nat
  ms : List Mint
  ys : List Mined
  xs : List Ext
  cols : List Str
  lists : List (List Stmt × Str)
def rdBlk (t n : Nat) : Rd (List Mint × List Form) := return (← ByteValidator.mints t, ← ByteValidator.forms c t n)
def LS.step (s : LS) (b : Str) : Option (LS × Blk) := do
  let t := s.len
  let cs ← cols b
  let u ← rdBlk c t b.length cs
  let v ← (u.1.2.mapM (ext c) : Rd _) u.2
  let ms := s.ms ++ u.1.1; let cur := u.1.2.flatMap (·.filed c) :: s.cur
  test ((∀ m ∈ u.1.1, m.t = t ∧ m.t < 2 ^ 25 ∧ m.i < 1024 ∧ m.v < 2 ^ 51 ∧ m.ow.length = 64) ∧ u.1.1.map (·.i) = List.range u.1.1.length)
  let names ← (u.1.2.flatMap (·.slots c)).foldlM (file1 c) s.names
  let ys ← mines c net g s u.1.2 v.1
  let an ← s.anc.head?
  let r ← grow c g ((ms.filter (·.t + c.delay = t)).map (·.cm c) ++ u.1.2.flatMap (·.cms)) t s.fr an
  let fs ← shut c g cur t s.files
  let w ← (if ys.isEmpty then some ([], v.2) else rlog v.2)
  test (∀ x ∈ w.2.take 11, x = [])
  let ls ← cover (ys.flatMap (·.st)).toArray w.1
  let l ← (moves c b t).run' cs
  test (ys.flatMap (·.ids) = l.2.flatMap (·.2.ids) ∧ signsB ys l.1)
  let p ← spend c s (part cs l.1) l.2 u.1.1 u.1.2
  return (⟨t + 1, ms.filter (t + 1 ≤ ·.t + c.delay), prune c (t + 1) names, if (t + 1) % c.E = 0 then [] else (u.1.2.flatMap (·.filed c)).reverse.map ([·]) ++ s.cur, r.1, r.2 :: s.anc.take (c.life - 1), fs, p.1, p.2⟩,
    ⟨c.no (c.br t).bd, u.1.1, ys, v.1, cs, ls⟩)
/-- All blocks. -/
def LS.run : LS → List Str → Option (LS × List Blk)
  | s, [] => some (s, [])
  | s, b :: bs => (s.step c net g b).bind fun r => (LS.run r.1 bs).map fun z => (z.1, r.2 :: z.2)
def ledgerV (bs : List Str) : Option (LS × List Blk) := (LS.init c g).bind (LS.run c net g · bs)
end ByteValidator
