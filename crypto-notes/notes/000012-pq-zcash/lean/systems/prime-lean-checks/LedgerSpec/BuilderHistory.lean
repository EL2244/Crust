import LedgerSpec.HistoryDemands
/-! The builder variant of this design's history: anchors, stretches, routing and trees of banks on names. No row here serves fused circuits. -/
namespace PrimeDesign.BuilderHist
variable (c : Cfg)
/-- Epoch, first and last anchor, R0; a prefix: depth and sides. -/
structure Net where (e : Nat) (lo hi R : W) deriving DecidableEq
structure Pref where (d bits : Nat) deriving DecidableEq
inductive Ob
  | stretch (a0 a1 : W) (dep : Nat) (M : W) | heap (e : Nat) (a0 a1 : W) (dep : Nat) (S : W) | routed (n : Net) (p : Pref) (dep : Nat) (S : W)
  | halves (n : Net) (p : Pref) (S0 S1 : W) | bank (n : Net) (p : Pref) (B : W) | pair (n : Net) (x y : W) | tree (n : Net) (r : W)
inductive Wt
  | stretchStart (a : W) (e : Nat) (n : W) | stretchJoin | heapStart (a : W) (e : Nat) (n : W) | heapAdd (n : W) | heapRoute (R : W)
  | stampRoute (a : W) (e : Nat) (n R : W) | emptyRoute (a : W) (e : Nat) (R : W) | routedJoin | halve (ctx : W) (o : Op) (S0 S1 : W) (l0 l1 : List W)
  | choose (b : Bool) | store (ctx a : W) (o : Op) (B : W) (cells : List (List W)) | bankPair | pairJoin | treeJoin | raise
  | down (l : List (List W × Nat)) | opn (p : Pref) (B : W)
  | born (a : W) (p : Pth) | lift (p : Option Pth) | cell (l sibs : List W) | mem (p : Pth)
/-- Bits i .. i + n - 1 of y, the first lowest. -/
def spell (y : W) (i : Nat) : Nat → Nat | 0 => 0 | n + 1 => spell y i n + 2 ^ n * (y.getLsbD (i + n)).toNat
/-- A stamp's fold into the anchor; steps refuse the empty stamp. -/
def fold (a : W) (e : Nat) (n : W) : Pg W := do need (e ≤ c.emax ∧ n ≠ (← name c .tg [])); h .st [a, num e, n]
def join (d d' : Nat) (t : Tag) (x y : W) : Pg W := do need (max d d' < c.dj); h t [x, y]
def Net.words (n : Net) : List W := [num n.e, n.lo, n.hi, n.R]
def leaf (n : Net) (p : Pref) (B : W) : Pg W := h .bk (n.words ++ [num p.d, num p.bits, B])
def halve (ctx S0 S1 : W) (l0 l1 : List W) (n : Net) (p : Pref) (ps : List Part) : Pg Ob := do
  need (p.d < 32 ∧ (∀ x ∈ nz l0, spell (c.cls n.R x) p.d 1 = 0) ∧ ∀ x ∈ nz l1, spell (c.cls n.R x) p.d 1 = 1)
  same c ctx ps [lst .tg S0 l0, lst .tg S1 l1]; pure (.halves n p S0 S1)
def close (ctx a B : W) (cs : List (List W)) (n : Net) (p : Pref) (ps : List Part) : Pg Ob := do
  need (n.e < c.emax ∧ n.lo = (← h .ep [a, num n.e]) ∧ ∀ l ∈ cs.zipIdx, ∀ x ∈ nz l.1, spell (c.cls n.R x) p.d c.cb = l.2)
  same c ctx ps [.set B (.cells cs)]; pure (.bank { n with hi := ← h .ep [n.hi, num (n.e + 1)] } p B)
def step : Wt → Option Ob → Option Ob → Pg Ob
  | .stretchStart a e n, none, none => do let a1 ← fold c a e n; pure (.stretch a a1 0 (← name c .anc [a1]))
  | .stretchJoin, some (.stretch a0 a1 d M), some (.stretch b0 b1 d' M') => do need (a1 = b0); pure (.stretch a0 b1 (max d d' + 1) (← join c d d' .jn M M'))
  | .heapStart a e n, none, none => do pure (.heap e a (← fold c a e n) 0 n)
  | .heapAdd n, some (.heap e a0 a1 d S), none => do pure (.heap e a0 (← fold c a1 e n) (d + 1) (← join c d 0 .jn S n))
  | .heapRoute R, some (.heap e a0 a1 d S), none => do need (R ≠ 0); pure (.routed ⟨e, a0, a1, R⟩ ⟨0, 0⟩ d S)
  | .stampRoute a e n R, none, none => do need (R ≠ 0); pure (.routed ⟨e, a, ← fold c a e n, R⟩ ⟨0, 0⟩ 0 n)
  | .emptyRoute a e R, none, none => do need (R ≠ 0 ∧ e ≤ c.emax); pure (.routed ⟨e, a, a, R⟩ ⟨0, 0⟩ 0 (← name c .tg []))
  | .routedJoin, some (.routed n p d S), some (.routed n' p' d' S') => do
    need (n.e = n'.e ∧ n.R = n'.R ∧ p = p' ∧ n.hi = n'.lo); pure (.routed { n with hi := n'.hi } p (max d d' + 1) (← join c d d' .jn S S'))
  | .halve ctx o S0 S1 l0 l1, some (.routed n p _ S), none => halve c ctx S0 S1 l0 l1 n p [.set S o]
  | .choose b, some (.halves n p S0 S1), none => pure (.routed n ⟨p.d + 1, p.bits + 2 ^ p.d * b.toNat⟩ 0 (if b then S1 else S0))
  | .store ctx a o B cs, some (.routed n p _ S), none => close c ctx a B cs n p [.set S o]
  | .bankPair, some (.bank n p B), some (.bank n' p' B') => do need (n = n'); pure (.pair n (← leaf n p B) (← leaf n' p' B'))
  | .pairJoin, some (.tree n r), some (.tree n' r') => do need (n = n'); pure (.pair n r r')
  | .treeJoin, some (.pair n x y), some (.pair n' x' y') => do need (n = n'); pure (.tree n (← h .bt [x, y, x', y']))
  | .raise, some (.tree n r), none => do pure (.tree n (← h .bt [r, r, r, r]))
  | .down l, some (.tree n r), none => do
    need (l.length = c.lv); pure (.tree n (← l.foldlM (fun r x => do need (x.1.length = 4 ∧ r = (← h .bt x.1)); get x.1[x.2]?) r))
  | .opn p B, some (.tree n r), none => do need (p.d ≤ 32 ∧ p.bits < 2 ^ 32 ∧ r = (← leaf n p B)); pure (.bank n p B)
  | _, _, _ => .fail
def head : Ob → Pg (List Nat × List W) | .stretch a b d M => pure ([1, d], [a, b, M]) | .tree n r => pure ([7, n.e], r :: n.words) | _ => .fail
/-- cm is in a list by a path; the anchor is the fold of that list. -/
def born : Wt → W → Nat → Pg (Nat × W)
  | .born a p, cm, e => do need (e ≤ c.emax ∧ p.up = []); pure (e, ← h .st [a, num e, ← p.name c .tg cm])
  | _, _, _ => .fail
/-- From a stretch's start or a member to its end. -/
def lift : Option Ob → Wt → W → Pg W
  | some (.stretch a0 a1 _ _), .lift none, a => do need (a = a0); pure a1
  | some (.stretch _ a1 _ M), .lift (some p), a => do need (M = (← p.name c .anc a)); pure a1
  | _, _, _ => .fail
/-- x has the bank's prefix; its cell, reached by a path, opens whole and does not hold x. -/
def absent : Option Ob → Wt → W → Pg Ext
  | some (.bank n p B), .cell l sibs, x => do
    need (n.e < c.emax ∧ x ≠ 0 ∧ spell (c.cls n.R x) 0 p.d = p.bits ∧ x ∉ l ∧ sibs.length = c.cb ∧
      B = (← path .bn (← chunks c c.cd l) (spell (c.cls n.R x) p.d c.cb) sibs)); pure ⟨n.e, n.lo, n.hi⟩
  | _, _, _ => .fail
/-- x is in the bank by a path; no prefix is tested. -/
def member : Option Ob → Wt → W → Pg Ext
  | some (.bank n _ B), .mem p, x => do
    need (p.sibs.length = c.cd ∧ p.up.length = c.cb ∧ B = (← path .bn (← p.root c x) p.j p.up)); pure ⟨n.e, n.lo, n.hi⟩
  | _, _, _ => .fail
/-- The validator keeps the last anchor, and entry and end-of-block anchors with their epochs. The last block of an epoch
leaves both its final anchor and the next entry anchor. -/
abbrev St := W × List (Nat × W)
def tick (s : St) (ht : Nat) (l : List (W × List W)) : Pg St := do
  let y := c.ep ht; let y' := c.ep (ht + 1)
  let a ← l.foldlM (fun a x => h .st [a, num y, x.1]) s.1
  let a' ← (if y < y' then h .ep [a, num y'] else pure a : Pg W)
  pure (a', (y', a') :: (y, a) :: s.2)
/-- R0 leaves at most a cell of the epoch's words on x's 32 bits. -/
def room (l : List W) (R x : W) : Bool := R ≠ 0 ∧ (l.filter fun u => spell (c.cls R u) 0 32 = spell (c.cls R x) 0 32).length ≤ c.ch * 2 ^ c.cd
end BuilderHist
open BuilderHist in
def histBuilder (c : Cfg) : Hist := ⟨St, Ob, Wt, do let a ← h .ep [0, num 0]; pure (a, [(0, a)]), (·.2), tick c, step c, born c, lift c, head,
  fun a e => h .ep [a, num e], absent c, member c, room c⟩
end PrimeDesign
