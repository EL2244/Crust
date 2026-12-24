import Validator.Aes
/-! The ledger as read from bytes. A faster implementation of the same primitives is proved equal to it. -/
namespace ByteValidator
/-- A branch: first height, name, least count of approvals, subsidy, largest size, price. -/
structure Br where
  (t0 : Nat) (bd : Str) (rs sub K price : Nat)
/-- The net: the parameter id pid (31 B), eras of E blocks, lag, life of anchors, delay of mints, the stop (V takes nothing from it on), caps on
all issue, prices and the subsidy of a block; notice; the first branch and later ones. A block follows the last branch listed that has begun. -/
structure Cfg where
  pid : Str
  (E lag life delay stop cap dear flow notice : Nat)
  (b0 : Br) (brs : List Br)
deriving instance Inhabited for Br, Cfg
def Cfg.br (c : Cfg) (t : Nat) : Br := (c.brs.filter (·.t0 ≤ t)).getLastD c.b0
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
/-- What a txid covers: net is the parameter id pid, 0, the branch's name; tp the clear part less evidence; outs the outputs less change. -/
structure Signed where
  (n R ex : Nat) (vbal : Int) (net tp : Str) (as outs parts : List Str)
  deriving DecidableEq
/-- A maker of coins: the strings under its txid (the first gives it), the ids that it takes, its coins of 52 bytes. -/
structure Move where
  (calls ids out : List Str)
structure Chain where
  len : Nat
  mints : List Mint
  forms : List Form
  (txs : List (Form × Signed)) (moves : List (Nat × Move))
variable (c : Cfg)
/-- The era of a block; the era e of an anchor; p: it serves past era e. -/
def Cfg.era (t : Nat) : Nat := t / c.E
def Cfg.ix (l : Nat) : Nat := (l - c.lag) / c.E
def Cfg.pb (l : Nat) : Bool := c.ix l < c.era (l + c.life - 1)
/-- Block t may spend on anchor t under the branch b. Ranges that V tests; K never falls, no price passes dear. -/
abbrev Cfg.Open (b : Br) (t : Nat) : Prop := c.ix t ≤ b.K ∧ t + c.delay < 2 ^ 25 ∧ c.era (t + c.delay) < 1023
def Cfg.Sane : Prop := (0 < c.delay ∧ 0 < c.lag ∧ 0 < c.life ∧ c.lag + c.life ≤ c.E ∧ c.E ≤ 2 ^ 15 ∧ c.dear < 2 ^ 32 ∧ c.notice ≤ c.E ∧ c.notice ≤ c.stop) ∧
  let z := c.b0 :: c.brs
  z.Pairwise (fun a b => a.t0 < b.t0 ∧ a.K ≤ b.K) ∧ ∀ b ∈ z, 0 < b.price ∧ b.price ≤ c.dear ∧ 0 < b.rs ∧ b.rs ≤ 16 ∧ b.t0 < c.stop ∧
    b.sub ≤ c.flow ∧ (b.t0 = 0 ∨ c.notice ≤ b.t0)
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
/-! Signed data; clear coins (id, value), the id being txid, number, date. -/
def fmc (i : Nat) (d : Str) : Str := frame 31 i d
def fmd (i : Nat) (d : Str) : Str := (H (fmc i d)).take 32
def Signed.tpc (s : Signed) : Str := fmc (2 ^ 38 + s.tp.length) (le 8 s.ex ++ s.tp)
def Signed.txc (s : Signed) : Str := let d := ([s.net, le 4 (s.n + 65536 * s.R), le 8 (s.vbal % 2 ^ 64).toNat, (H s.tpc).take 32] ++
  s.as ++ s.outs ++ s.parts.map fun p => fmd p.length p).flatten; frame 16 d.length d
def Form.clear (f : Form) : Rd (Signed × Move) := do
  let ps ← f.pl.mapM fun x => do let t ← get 5 (min 20 x); return (← get 6 (x - 20)) ++ t
  let k := min f.tl 1; let ro ← num 7 k; let ids ← num 7 k >>= many (get 7 38); let out ← num 7 k >>= many (get 7 52)
  let _ ← get 7 ((if ro = 1 then 164 else if ro = 0 then 0 else 64) + 64 * ids.length)
  let s : Signed := ⟨f.n, if f.w / 2 ^ 66 % 4 = 3 then f.x / 4096 + 1 else min ((f.n + 1) / 2) (c.br f.t).rs, f.ex, f.vbal,
    c.pid ++ 0 :: (c.br f.t).bd, le k ro ++ le k ids.length ++ ids.flatten ++ le k out.length ++ out.flatten, f.as, f.cms.tail, ps⟩
  return (s, ⟨[s.txc, s.tpc], ids, out⟩)
def base (cb : List Str) : Move := ⟨[frame 31 (2 * 2 ^ 48 + 3 * 2 ^ 40 + 52 * cb.length) cb.flatten], [], cb⟩
/-- The forms of block t with their signed data; as makers, then the coinbase, each with the chain height. -/
def moves (b : Str) (t : Nat) : Rd (List (Form × Signed) × List (Nat × Move)) := do
  let cb ← leb 0 5 >>= many (get 0 52); let f ← forms c t b.length; let l ← f.mapM (·.clear c)
  return (f.zip (l.map Prod.fst), (l.map Prod.snd ++ [base cb]).map (val (b.take 4), ·))
def Chain.add (ch : Chain) (b : Str) : Option Chain := do
  let (m, f) ← (return (← ByteValidator.mints ch.len, ← ByteValidator.forms c ch.len b.length) : Rd _).run' (← cols b)
  let z ← cols b >>= (ByteValidator.moves c b ch.len).run'
  return ⟨ch.len + 1, ch.mints ++ m, ch.forms ++ f, ch.txs ++ z.1, ch.moves ++ z.2⟩
def parse (bs : List Str) : Option Chain := bs.foldlM (Chain.add c) ⟨0, [], [], [], []⟩
/-- What block t says of the height notice blocks on: the stop, a branch's name, or nothing. -/
def Cfg.word (t : Nat) : Str := let u := t + c.notice
  if c.notice = 0 then [] else if u = c.stop then [1] else (c.brs.find? (·.t0 = u)).elim [0] (2 :: ·.bd)
/-- Block t holds its word, and nothing else, after the signatures. -/
def announce (t : Nat) (b : Str) : Option Nat := do
  let u ← cols b; let y := u[11]!.drop (17088 * (← (moves c b t).run' u).1.countP (·.2.tp.head? = some 2))
  if y = c.word t then some (t + 1) else none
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
/-- No block from the stop on; anchors are alive; a mint or deposit is born within its branch's size (a stop may come first). -/
def Timely : Prop := ch.len ≤ c.stop ∧ (∀ m ∈ ch.mints, c.Open (c.br m.t) (m.t + c.delay + 1)) ∧
  ∀ x ∈ ch.forms, (x.l ≤ x.t ∧ x.t < x.l + c.life) ∧ (x.vbal < 0 → c.Open (c.br x.t) (x.t + 1))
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
  | move {m s} : m ∈ ch.moves → s ∈ m.2.calls → Pub cl s
  | note {o f s} : o ∈ cl → f < 1024 → s ∈ [o.nkc c, o.pkc c, o.owc c, o.call c, o.yc c f, two 12 0 (H (o.yc c f)) []] → Pub cl s
end Chain
def Move.coins (m : Move) (y : Nat) : List (Str × Nat) :=
  m.out.zipIdx.map fun z => ((H (m.calls.headD [])).take 32 ++ le 2 z.2 ++ le 4 (if m.ids = [] then y else 0), val (z.1.take 8))
/-- The sum of unspent coins: each id taken must remove an earlier coin. -/
def Chain.purse (ch : Chain) : Option Nat := do
  let take := fun (s : List (Str × Nat)) i => if s.any (·.1 = i) then some (s.eraseP (·.1 = i)) else none
  return ((← ch.moves.foldlM (fun s m => (· ++ m.2.coins m.1) <$> m.2.ids.foldlM take s) []).map (·.2)).sum
/-- Two strings of S agree under g. -/
def Pair (g : Str → Str) (S : Str → Prop) : Prop := ∃ s s', S s ∧ S s' ∧ s ≠ s' ∧ g (H s) = g (H s')
/-! Txids, plans, accounts; what a program names. -/
namespace Signed
variable (s : Signed)
def Fits : Prop := (0 < s.n ∧ s.n < 2 ^ 16 ∧ s.R < 2 ^ 16 ∧ s.ex < 2 ^ 64 ∧ s.vbal.natAbs < 2 ^ 63 ∧ s.tp.length < 2 ^ 38) ∧
  s.as.map List.length = .replicate ((s.n + 1) / 2) 32 ∧ s.outs.map List.length = .replicate (s.n - 1) 62 ∧
  s.parts.length = s.n ∧ s.net.length = 64 ∧ ∀ p ∈ s.parts, p.length < 2 ^ 38
/-- The txid, and the strings under it. -/
def m : Str := (H s.txc).take 32
def calls : List Str := s.txc :: s.tpc :: s.parts.map fun p => fmc p.length p
/-- The word that names the first clear input. -/
def id : Str := if s.tp.getD 1 0 = 0 then zero 64 else (s.tp.drop 2).take 38 ++ zero 25 ++ [1]
end Signed
/-- An opening of the word B of group g of n actions: change w - fee on ow, the inputs c0, c1; hd holds th, sm, acc, rem. -/
structure Plan where
  (hd ow id c0 c1 kd : Str) (n g w cap lmax : Nat)
namespace Plan
variable (q : Plan)
def Fits : Prop := [q.hd, q.ow, q.id, q.c0, q.c1, q.kd].map List.length = [44, 64, 64, 64, 64, 64] ∧ q.n < 4096 ∧ q.g < 2048 ∧
  q.w < 2 ^ 64 ∧ q.cap < 2 ^ 64 ∧ q.lmax < 2 ^ 64
def fe : Str := two 15 0 q.ow (le 8 q.w ++ le 8 q.cap ++ le 8 q.lmax)
def D0 : Str := two 15 1 (H q.fe) q.id
def D1 : Str := two 14 1 (H q.D0) q.c0
def D2 : Str := two 14 2 (H q.D1) q.c1
def D3 : Str := two 14 3 (H q.D2) q.kd
def B : Str := two 13 (q.n + 4096 * q.g) q.hd (H q.D3)
def calls : List Str := [q.fe, q.D0, q.D1, q.D2, q.D3, q.B, two 12 0 (H q.B) []]
end Plan
/-- A place of an account: a key's word Y with its upgrade word, a pad, or any leaf. -/
inductive Place | key (Y uw : Str) | pad | raw (x : Str)
def vkc (Y : Str) : Str := frame 1 56 (le 8 1 ++ Y)
def subc (k i : Nat) (a b : Str) : Str := two 31 (k * 2 ^ 40 + i) a b
def Place.calls (p : Nat) : Place → List Str | key Y uw => [two 2 0 (H (vkc Y)) uw, vkc Y] | pad => [subc 3 p [] []] | raw _ => []
def Place.leaf (p : Nat) : Place → Str | raw x => x | a => H ((a.calls p).headD [])
/-- t of 16 places must approve; kd = H po; bl opens the word ak of a note on the account. -/
structure Acct where
  (t : Nat) (hv bl : Str) (pl : Nat → Place)
namespace Acct
variable (a : Acct)
def node : Nat → Nat → Str
  | 0, p => (a.pl p).leaf p
  | d + 1, p => H (subc 2 (d + 1) (node d (2 * p)) (node d (2 * p + 1)))
def po : Str := subc 1 (2 ^ a.t - 1) (a.node 4 0) a.hv
def akc : Str := two 3 0 a.bl (H a.po)
def Fits : Prop := a.t ≤ 16 ∧ a.hv.length = 64 ∧ a.bl.length = 32 ∧
  ∀ p < 16, (a.node 0 p).length = 64 ∧ ∀ Y r, a.pl p = .key Y r → Y.length = 48 ∧ r.length = 64
end Acct
/-- All that the program names. -/
structure Claims where
  (notes : List Note) (signed : List Signed) (plans : List Plan) (accts : List Acct) (strs : List Str)
namespace Claims
variable (N : Claims) (ch : Chain)
def Fits : Prop := (∀ o ∈ N.notes, o.Fits) ∧ (∀ s ∈ N.signed, s.Fits) ∧ (∀ q ∈ N.plans, q.Fits) ∧ ∀ a ∈ N.accts, a.Fits
/-- Two forms have one txid; or a form is mined past its expiry or its anchor's life, or departs from named data with its txid,
or from a named opening of one of its words a_g. -/
def Dev : Prop := ¬ (ch.txs.map (·.2.m)).Nodup ∨ ∃ z ∈ ch.txs, (0 < z.2.ex ∧ z.2.ex < z.1.t ∨ z.1.l + c.life ≤ z.1.t) ∨
  (∃ s ∈ N.signed, s.m = z.2.m ∧ s ≠ z.2) ∨ ∃ q ∈ N.plans, ∃ g : Nat,
  z.1.as[g]? = name (H q.B) ∧ ¬ (q.n = z.1.n ∧ q.g = g ∧ q.id = z.2.id ∧ z.1.l ≤ q.lmax ∧
    (g = 0 → z.1.fee ≤ q.cap ∧ z.1.fee ≤ q.w ∧ z.1.cms[0]? = (H (cmc c q.ow ((H (z.1.alc 0)).take 32) 0 (q.w - z.1.fee))).take 62) ∧
    ∀ o ∈ N.notes, ∀ j < 2, ((if j = 0 then q.c0 else q.c1) = wd (o.cm c) 0 ↔ z.1.Shows c (2 * g + j) o) ∧
      (z.1.Shows c (2 * g + j) o → ¬ ch.Live c o))
/-- A note of an account is spent under txid m, while all but fewer than t places are pads or keys that are clean for m. -/
def Thf (Clean : Str → Str → Prop) : Prop := ∃ a ∈ N.accts, ∃ o ∈ N.notes, o.ak = H a.akc ∧ ∃ z ∈ ch.txs, ∃ i, z.1.Shows c i o ∧
  ∃ dirty : List Nat, dirty.length < a.t ∧ ∀ p < 16, p ∈ dirty ∨ a.pl p = .pad ∨ ∃ Y r, a.pl p = .key Y r ∧ Clean Y z.2.m
/-- Strings that anyone hashes from the chain and the names. -/
inductive Pub : Str → Prop
  | chain {s} : ch.Pub c N.notes s ∨ s ∈ N.strs → Pub s
  | signed {x s} : x ∈ N.signed ++ ch.txs.map (·.2) → s ∈ x.calls → Pub s
  | plan {q s} : q ∈ N.plans → s ∈ q.calls → Pub s
  | acct {a p d s} : a ∈ N.accts → p < 16 → d < 4 →
      s ∈ a.akc :: a.po :: subc 2 (d + 1) (a.node d (2 * p)) (a.node d (2 * p + 1)) :: (a.pl p).calls p → Pub s
end Claims
/-! Calls of G on long inputs: letter a, flags f, length r, counter j, link c, 80 bytes; n bytes of an answer from block j on. -/
def zf (n : Nat) (s : Str) : Str := s ++ zero (n - s.length)
def ascii (s : String) : Str := s.toList.map fun x => Fin.ofNat 256 x.toNat
def role (r : String) : Str := let s := ascii ("pq logged G " ++ r); s ++ List.replicate (40 - s.length) 32
def gpt (a f r j : Nat) (c d : Str) : Pt := le 1 a ++ le 1 f ++ le 2 r ++ le 4 j ++ c ++ zf 80 d
def Ans.out (y : Ans) (n j : Nat) : Str := (((List.range ((n + 63) / 64)).map fun i => (y (Fin.ofNat 512 (j + i))).1).flatten).take n
end ByteValidator
