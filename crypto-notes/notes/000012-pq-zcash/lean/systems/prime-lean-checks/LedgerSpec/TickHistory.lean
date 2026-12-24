import LedgerSpec.HistoryDemands
/-! A history of ticks: a block with stamps ends on a tree of its epoch's earlier positions (depth dj; the cap on stamps never
fills it); validators sort each epoch into a file, which the boundary digest absorbs. No builder, no object. -/
namespace PrimeDesign.SparseTrees
/-- The tree of depth d on the first 2^d words; empty is H_em(), not 0. -/
def sparse (t : Tag) : Nat → List W → Pg W
  | _, [] => h .em []
  | 0, x :: _ => pure x
  | d + 1, l => do h t [← sparse t d (l.take (2 ^ d)), ← sparse t d (l.drop (2 ^ d))]
/-- Place and siblings; the root above x at exactly depth d. -/
structure Pos where (i : Nat) (sibs : List W)
def Pos.root (p : Pos) (t : Tag) (d : Nat) (x : W) : Pg W := do need (p.sibs.length = d ∧ p.i < 2 ^ d ∧ x ≠ (← h .em [])); path t x p.i p.sibs
/-- The file of an epoch: its words, byte-reversed, in order; a leaf is two neighbours, 0 and the top word closing the ends. -/
def file (l : List W) : Pg W := do
  let z := sorted (l.map swap)
  sparse .yf (lg (z.length + 1)) (← ((0 :: z).zip (z ++ [-1])).mapM fun g => h .yl [g.1, g.2])
end SparseTrees
namespace FileHist
variable (c : Cfg)
/-- The word that shuts epoch e (never named by a stamp): final anchor, file, entry. The next entry is a digest of it. -/
def shut (fin : W) (e : Nat) (file lo : W) : Pg W := do need (e ≤ c.emax); h .ez [fin, num e, file, lo]
inductive Wt | born (a : W) (p : Pth) | lift (p : SparseTrees.Pos) | shut (e : Nat) (file lo : W) | gap (e : Nat) (fin lo z z' : W) (p : SparseTrees.Pos)
/-- cm is in a stamp's list by a path; the anchor is the tick of that list. A lift climbs the tree of positions, or shuts the epoch. -/
def born : Wt → W → Nat → Pg (Nat × W)
  | .born a p, cm, e => do need (e ≤ c.emax ∧ p.up = []); pure (e, ← h .st [a, num e, ← p.name c .tg cm]) | _, _, _ => .fail
def lift : Option Empty → Wt → W → Pg W
  | _, .lift p, a => do h .zb [← p.root .ys c.dj a] | _, .shut e f lo, a => shut c a e f lo | _, _, _ => .fail
/-- A leaf (z, z') of the file of e. Absent: x lies strictly between. Member: x is z, not the closing 0. -/
def look (absent : Bool) : Option Empty → Wt → W → Pg Ext
  | _, .gap e fin lo z z' p, x => do
    need (e < c.emax ∧ p.sibs.length ≤ 64 ∧ if absent then z < swap x ∧ swap x < z' else swap x = z ∧ x ≠ 0)
    pure ⟨e, lo, ← h .ep [← shut c fin e (← path .yf (← h .yl [z, z']) p.i p.sibs) lo, num (e + 1)]⟩
  | _, _, _ => .fail
/-- The last anchor, this epoch's entry, positions (entry first) and words, the anchors seen. -/
structure St where (a lo : W) (pos words : List W) (seen : List (Nat × W))
def tick (s : St) (ht : Nat) (l : List (W × List W)) : Pg St := do
  let y := c.ep ht; let ws := s.words ++ l.flatMap (·.2)
  let t ← l.foldlM (fun t x => do let a ← h .st [t.1, num y, x.1]; pure (a, t.2 ++ [a])) (s.a, s.pos)
  let t ← (if l = [] then pure t else do let b ← h .zb [← SparseTrees.sparse .ys c.dj t.2]; pure (b, t.2 ++ [b]) : Pg _)
  if y < c.ep (ht + 1) then do let a ← h .ep [← shut c t.1 y (← SparseTrees.file ws) s.lo, num (y + 1)]; pure ⟨a, a, [a], [], (y + 1, a) :: (y, t.1) :: s.seen⟩
  else pure ⟨t.1, s.lo, t.2, ws, (y, t.1) :: s.seen⟩
end FileHist
open FileHist in
def histFile (c : Cfg) : Hist := ⟨St, Empty, Wt, do let a ← h .ep [0, num 0]; pure ⟨a, a, [a], [], [(0, a)]⟩, (·.seen), tick c,
  fun _ _ _ => .fail, born c, lift c, fun _ => .fail, fun a e => h .ep [a, num e], look c true, look c false,
  fun _ _ x => x ≠ .allOnes 256⟩
end PrimeDesign
