import Validator.ValidatorParts.Fast
/-! The ledger as read from bytes. A faster implementation of the same primitives is proved equal to it. -/
namespace ByteValidator
/-- The net: the parameter id pid (31 B), eras of E blocks, lag, life of anchors, delay of mints;
the branch's name, least count of approvals, subsidy. -/
structure Cfg where
  pid : Str
  (E lag life delay : Nat)
  bd : Str
  (rs sub : Nat)
/-- Mint i of block t brings v into the pool. -/
structure Mint where
  (t i : Nat)
  ow : Str
  v : Nat
/-- A form of block t on anchor l: n outputs cms (change first), names nf (n of era e, then n of era e + 1 iff p);
fee and vbal leave the pool; w, x, ex, tl, pl are kept for V. -/
structure Form where
  (t l n fee w x ex tl : Nat)
  vbal : Int
  pl : List Nat
  (as cms nf : List Str)
structure Chain where
  len : Nat
  mints : List Mint
  forms : List Form
variable (c : Cfg)
/-- The era of a block; the era e of an anchor; p: it serves past era e. -/
def Cfg.era (t : Nat) : Nat := t / c.E
def Cfg.ix (l : Nat) : Nat := (l - c.lag) / c.E
def Cfg.pb (l : Nat) : Bool := c.ix l < c.era (l + c.life - 1)

/-! Parsing: a block is a header of 196 bytes and twelve columns. -/
abbrev Rd := StateT (List Str) Option
def get (k n : Nat) : Rd Str := fun s => let x := s.getD k []; if (x.take n).length = n then some (x.take n, s.set k (x.drop n)) else none
def num (k n : Nat) : Rd Nat := val <$> get k n
def leb (k : Nat) : Nat → Rd Nat
  | 0 => failure
  | f + 1 => do let b ← num k 1; if b < 128 then pure b else return b - 128 + 128 * (← leb k f)
def many {α : Type} (p : Rd α) : Nat → Rd (List α)
  | 0 => pure []
  | n + 1 => return (← p) :: (← many p n)
def cols (b : Str) : Option (List Str) := (many (leb 0 5 >>= get 0) 12).run' [b.drop 196]
def mints (t : Nat) : Rd (List Mint) := do
  let _ ← get 0 (52 * (← leb 0 5))
  let l ← many (get 0 83) (← leb 0 5)
  return l.zipIdx.map fun z => ⟨t, z.2, z.1.take 64, val (z.1.drop 76)⟩
def form (t : Nat) : Rd Form := do
  let w ← num 1 9
  let x ← if w / 2 ^ 66 % 4 = 3 then num 1 2 else pure (w / 2 ^ 66 % 4 + 2)
  let v ← num 1 (7 * (w / 2 ^ 70 % 2))
  let ex ← num 1 (4 * (w / 2 ^ 68 % 2))
  let tl ← if w / 2 ^ 69 % 2 = 1 then leb 1 5 else pure 0
  let n := x % 4096; let l := t - (t + 2 ^ 15 - w % 2 ^ 15) % 2 ^ 15
  return ⟨t, l, n, w / 2 ^ 15 % 2 ^ 51, w, x, ex, tl, if v < 2 ^ 55 then v else v - 2 ^ 56, ← many (leb 1 5) n,
    ← many (get 2 32) ((n + 1) / 2), ← many (get 3 62) n, ← many (get 4 32) (if c.pb l then 2 * n else n)⟩
def forms (t : Nat) : Nat → Rd (List Form)
  | 0 => pure []
  | f + 1 => fun s => if s.getD 1 [] = [] then some ([], s) else (return (← form c t) :: (← forms t f)) s
def Chain.add (ch : Chain) (b : Str) : Option Chain := do
  let (m, f) ← (return (← ByteValidator.mints ch.len, ← ByteValidator.forms c ch.len b.length) : Rd _).run' (← cols b)
  return ⟨ch.len + 1, ch.mints ++ m, ch.forms ++ f⟩
def parse (bs : List Str) : Option Chain := bs.foldlM (Chain.add c) ⟨0, [], []⟩

/-! Notes and names. two is a call on two words. -/
def two (t i : Nat) (a b : Str) : Str := frame t i (a ++ zero (64 - a.length) ++ b)
def bn (i : Nat) (d : Str) : Str := frame 31 (4 * 2 ^ 40 + i) d
/-- 32 bytes, bit 0 set to 1 + bit 1. -/
def nmf (x : Str) : Str := let k := val (x.take 32) / 2; le 32 (2 * k + 1 - k % 2)
def name (y : Str) : Str := nmf (H (two 12 0 y []))
def cmc (ow a : Str) (j v : Nat) : Str := two 7 v ow (a ++ le 1 j ++ c.pid)
def dmc (s : Str) (f : Nat) : Str := two 11 f (s ++ c.pid) []
def wd (cm : Str) (b : Nat) : Str := cm ++ le 2 (b + 4096)
/-- An opening, on any account word ak: its leaf cm, and its name nf f in era f. -/
structure Note where
  (ak nk rcm a : Str)
  (j v : Nat)
namespace Note
variable (o : Note)
def Fits : Prop := o.ak.length = 64 ∧ o.nk.length = 32 ∧ o.rcm.length = 32 ∧ o.a.length = 32 ∧ o.j < 2 ^ 8 ∧ o.v < 2 ^ 51
def nkc : Str := two 4 0 o.nk c.pid
def pkc : Str := two 5 0 o.ak (H (o.nkc c))
def owc : Str := two 6 0 o.rcm (H (o.pkc c))
def call : Str := cmc c (H (o.owc c)) o.a o.j o.v
def cm : Str := (H (o.call c)).take 62
def kx : Str := (List.zipWith (· ^^^ ·) (H (two 8 0 o.nk (wd (o.cm c) 0))) (H (two 9 0 o.rcm (wd (o.cm c) 0)))).take 32
def yc (f : Nat) : Str := two 10 f (o.kx c ++ c.pid) (wd (o.cm c) 0)
def nf (f : Nat) : Str := name (H (o.yc c f))
end Note
def Mint.alc (m : Mint) : Str := bn (2 ^ 38 + m.i / 256) (le 8 m.t)
def Mint.call (m : Mint) : Str := cmc c m.ow ((H m.alc).take 32) (m.i % 256) m.v
def Mint.cm (m : Mint) : Str := (H (m.call c)).take 62
def Form.Ac (x : Form) : Str := bn x.as.length x.as.flatten
def Form.alc (x : Form) (g : Nat) : Str := bn (2 ^ 39 + g) (H x.Ac)
/-- The names that the form files in the era of its block. -/
def Form.filed (x : Form) : List Str := (x.nf.drop ((c.era x.t - c.ix x.l) * x.n)).take x.n
/-- Action i shows a name of o. -/
def Form.Shows (x : Form) (i : Nat) (o : Note) : Prop := i < x.n ∧ ∃ f < 1024, x.nf[i]? = o.nf c f ∨ x.nf[x.n + i]? = o.nf c f
namespace Chain
variable (ch : Chain)
def file (f : Nat) : List Str := (ch.forms.filter (c.era ·.t = f)).flatMap (·.filed c)
/-- The leaves of block t: mints due, then outputs. -/
def born (t : Nat) : List Str := (ch.mints.filter (·.t + c.delay = t)).map (·.cm c) ++ (ch.forms.filter (·.t = t)).flatMap (·.cms)
/-- Born, and no name filed since; mints born less all that left; live notes exceed it; a note shown twice, or a leaf made twice. -/
def Live (o : Note) : Prop := ∃ t < ch.len, o.cm c ∈ ch.born c t ∧ ∀ f, c.era t ≤ f → f < 1024 → o.nf c f ∉ ch.file c f
def pool : Int := (((ch.mints.filter (·.t + c.delay < ch.len)).map (·.v)).sum : Nat) - (ch.forms.map fun x => x.vbal + (x.fee : Int)).sum
def Sup (cl : List Note) : Prop := cl.Nodup ∧ (∀ o ∈ cl, ch.Live c o) ∧ ch.pool c < ((cl.map (·.v)).sum : Nat)
def Dbl (cl : List Note) : Prop := (∃ o ∈ cl, ∃ k k' : Fin ch.forms.length, ∃ i i', (k, i) ≠ (k', i') ∧ ch.forms[k].Shows c i o ∧
  ch.forms[k'].Shows c i' o) ∨ ¬ (ch.mints.map (·.cm c) ++ ch.forms.flatMap (·.cms)).Nodup
/-- Trees under tag t; the leaves under anchor l; the leaves of file f. -/
def _root_.ByteValidator.tn (t : Nat) (lf : Nat → Str) : Nat → Nat → Str
  | 0, p => lf p
  | d + 1, p => H (two t (d + 1) (tn t lf d (2 * p)) (tn t lf d (2 * p + 1)))
def leaf (l p : Nat) : Str :=
  (((ch.born c (p / 2 ^ 15))[p % 2 ^ 15]?).filter fun _ => p / 2 ^ 15 < l).elim (zero 64) (wd · (c.era (p / 2 ^ 15)))
def key (f j : Nat) : Str := le 32 ((0 :: ((ch.file c f).map val).mergeSort).getD j (2 ^ 256 - 1))
def flc (f j : Nat) : Str := frame 24 0 (ch.key c f (3 * j) ++ ch.key c f (3 * j + 1) ++ ch.key c f (3 * j + 2) ++ ch.key c f (3 * j + 3))
/-- Strings that anyone hashes from the chain and the claimed notes (trees are sparse: few strings differ). -/
inductive Pub (cl : List Note) : Str → Prop
  | tree {x d p} : x ∈ ch.forms → d < 40 → Pub cl (two 23 (d + 1) (tn 23 (ch.leaf c x.l) d (2 * p)) (tn 23 (ch.leaf c x.l) d (2 * p + 1)))
  | fl {f j} : Pub cl (ch.flc c f j)
  | fn {f d p} : d < 19 → Pub cl (two 25 (d + 1) (tn 25 (H ∘ ch.flc c f) d (2 * p)) (tn 25 (H ∘ ch.flc c f) d (2 * p + 1)))
  | mint {m s} : m ∈ ch.mints → s ∈ [m.alc, m.call c] → Pub cl s
  | form {x g s} : x ∈ ch.forms → g ≤ x.n / 2 → s ∈ [x.Ac, x.alc g, cmc c [] ((H (x.alc g)).take 32) 1 0,
      dmc c (zero 32) (c.ix x.l), two 12 0 (H (dmc c (zero 32) (c.ix x.l))) []] → Pub cl s
  | note {o f s} : o ∈ cl → f < 1024 → s ∈ [o.nkc c, o.pkc c, o.owc c, o.call c, o.yc c f, two 12 0 (H (o.yc c f)) []] → Pub cl s
end Chain
/-! Clear coins: (id, value), the id being txid, number, date. -/
def fmd (i : Nat) (d : Str) : Str := (H (frame 31 i d)).take 32
def named (tx : Str) (y : Nat) (l : List Str) : List (Str × Nat) :=
  l.zipIdx.map fun z => ((H tx).take 32 ++ le 2 z.2 ++ le 4 y, val (z.1.take 8))
/-- The ids that a form takes and the coins that it makes, at chain height y. -/
def Form.clear (y : Nat) (f : Form) : Rd (List Str × List (Str × Nat)) := do
  let lam ← f.pl.mapM fun x => do let t ← get 5 (min 20 x); return fmd x ((← get 6 (x - 20)) ++ t)
  if f.tl = 0 then return ([], [])
  let ro ← num 7 1; let ids ← num 7 1 >>= many (get 7 38); let out ← num 7 1 >>= many (get 7 52)
  let _ ← get 7 ((if ro = 1 then 164 else if ro = 0 then 0 else 64) + 64 * ids.length)
  let tp := le 1 ro ++ le 1 ids.length ++ ids.flatten ++ le 1 out.length ++ out.flatten
  let R := if f.w / 2 ^ 66 % 4 = 3 then f.x / 4096 + 1 else min ((f.n + 1) / 2) c.rs
  let d := ([c.pid, [0], c.bd, le 4 (f.n + 65536 * R), le 8 (f.vbal % 2 ^ 64).toNat, fmd (2 ^ 38 + tp.length) (le 8 f.ex ++ tp)] ++
    f.as ++ f.cms.tail ++ lam).flatten
  return (ids, named (frame 16 d.length d) (if ids = [] then y else 0) out)
/-- The same for all forms of block t, then its coinbase; the sum of unspent coins: each id taken must remove an earlier coin. -/
def moves (b : Str) (t : Nat) : Rd (List (List Str × List (Str × Nat))) := do
  let cb ← leb 0 5 >>= many (get 0 52); let y := val (b.take 4)
  return (← (← forms c t b.length).mapM (·.clear c y)) ++
    [([], named (frame 31 (2 * 2 ^ 48 + 3 * 2 ^ 40 + 52 * cb.length) cb.flatten) y cb)]
def purse (bs : List Str) : Option Nat := do
  let l := (← bs.zipIdx.mapM fun z => cols z.1 >>= (moves c z.1 z.2).run').flatten
  let take := fun (s : List (Str × Nat)) i => if s.any (·.1 = i) then some (s.eraseP (·.1 = i)) else none
  return ((← l.foldlM (fun s m => (· ++ m.2) <$> m.1.foldlM take s) []).map (·.2)).sum
/-- Two strings of S agree under g. -/
def Pair (g : Str → Str) (S : Str → Prop) : Prop := ∃ s s', S s ∧ S s' ∧ s ≠ s' ∧ g (H s) = g (H s')
end ByteValidator
