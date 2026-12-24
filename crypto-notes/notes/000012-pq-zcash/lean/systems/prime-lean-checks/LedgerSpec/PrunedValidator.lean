import LedgerSpec.CoinSet
import LedgerSpec.TickHistory
/-! A pruned validator that undoes d blocks. It runs block itself, on a view rebuilt from what it keeps: words and anchors of the last 2E + d blocks, one
small record for each of d blocks. It matches forget, which ALONE takes replays and respends: Stands joins it to the coin set of its chain, replayed; a set
kept under undo, joined nodes and keys by height are not in that clause. A seam mined again is sorted again. A node with a deferred root, a file
cache, shortened words or a header test is another program. Outside: choice of fork, deeper forks, disks, time. Sizes are crude; calls outside tick are
block's, on its bytes. -/
namespace PrimeDesign.PrunedValidator
variable (c : Cfg) (acc : W → W → Str → Bool) (d : Nat) (E : Env)
/-- The frontier of the position tree: full left siblings from the top, or the root once full. -/
abbrev Fr := List (Option W) ⊕ W
def push (x : W) : Nat → List (Option W) → Pg Fr
  | 0, _ => pure (.inr x)
  | n + 1, p => do match p.headD none, ← push x n p.tail with
    | none, .inr u => pure (.inl [some u]) | some w, .inr u => do pure (.inr (← h .ys [w, u])) | o, .inl r => pure (.inl (o :: r))
def add (x : W) : Fr → Pg (W × Fr) | .inl p => do pure (x, ← push x c.dj p) | f => pure (x, f)
def root : Fr → Pg W | .inr w => pure w | .inl p => do let e ← h .em []; p.foldrM (fun o r => h .ys (o.elim [r, e] ([·, r]))) e
structure St where (a lo : W) (fr : Fr) (words : List W) (seen : List (Nat × W))
/-- FileHist.tick on the frontier; it gives the block's words and new anchors only. -/
def tick (s : St) (ht : Nat) (l : List (W × List W)) : Pg St := do
  let y := c.ep ht; let ws := l.flatMap (·.2)
  let t ← l.foldlM (fun t x => do add c (← h .st [t.1, num y, x.1]) t.2) (s.a, s.fr)
  let t ← (if l = [] then pure t else do add c (← h .zb [← root t.2]) t.2 : Pg _)
  if y < c.ep (ht + 1) then do
    let u ← add c (← h .ep [← FileHist.shut c t.1 y (← SparseTrees.file (s.words ++ ws)) s.lo, num (y + 1)]) (.inl []); pure ⟨u.1, u.1, u.2, ws, [(y + 1, u.1), (y, t.1)]⟩
  else pure ⟨t.1, s.lo, t.2, ws, [(y, t.1)]⟩
def hist : Hist := { histFile c with St := St, init := .fail, seen := (·.seen), tick := tick c }
/-- Height, last anchor, entry, frontier, pool. log: height, words, anchors of a block, newest first. -/
structure Core where (len : Nat) (a lo : W) (fr : Fr) (pool : Int)
structure Nd where (now : Core) (undo : List Core) (log : List (Nat × List W × List (Nat × W)))
def stub (w : W) : Body := ⟨⟨[], [], [], 0, true, 0, [], 0, []⟩, [], 0, w⟩
def Nd.view (n : Nd) : View (hist c) := let k := n.now
  ⟨⟨k.a, k.lo, k.fr, (n.log.reverse.filter (c.ep ·.1 = c.ep k.len)).flatMap (·.2.1), n.log.flatMap (·.2.2)⟩,
    ⟨k.len, n.log.flatMap fun e => e.2.1.map fun w => (e.1, stub w)⟩, [], []⟩
def start : Pg Nd := do let u ← add c (← h .ep [0, num 0]) (.inl []); pure ⟨⟨0, u.1, u.1, u.2, 0⟩, [], [(0, [], [(0, u.1)])]⟩
/-- Connect (with the stamps owed); disconnect, which means nothing once undo is empty. -/
def Nd.on (n : Nd) (s : Str) : Pg (Nd × List (W × W)) := do
  let v ← block c (hist c) acc (n.view c) s
  pure (⟨⟨v.ch.len, v.st.a, v.st.lo, v.st.fr, n.now.pool + v.ch.pool⟩, (n.now :: n.undo).take d,
    ((n.now.len, v.st.words, v.st.seen) :: n.log).take (2 * 2 ^ c.lgE + d)⟩, v.owed)
def Nd.off (n : Nd) : Nd := ⟨n.undo.headD n.now, n.undo.tail, n.log.tail⟩
/-- The node holds chain bs and may drop k blocks. -/
inductive Reach : List Str → Nat → Nd → Prop
  | start {n} : (start c).run E = some n → Reach [] 0 n
  | on {bs k n s y} : Reach bs k n → (n.on c acc d s).run E = some y → Reach (bs ++ [s]) (min (k + 1) d) y.1
  | off {bs k n} : Reach bs (k + 1) n → Reach bs.dropLast k n.off
/-- It starts; forget takes bs; same pool, live anchors; the next block is taken by both or neither, with the same stamps owed; sizes; calls of a tick. -/
def Pruned : Prop := ∀ c acc d E, ((start c).run E).isSome ∧ ∀ bs k n, Reach c acc d E bs k n → ∃ v, (forget c (histFile c) acc bs).run E = some v ∧
  n.now.pool = v.ch.pool ∧ (∀ x, c.ep bs.length ≤ x.1 + 1 → (x ∈ (n.view c).st.seen ↔ x ∈ v.st.seen)) ∧
  (∀ s, ((n.on c acc d s).run E).map (v.owed ++ ·.2) = ((onto c _ acc v s).run E).map (·.owed)) ∧
  n.undo.length = k ∧ k ≤ d ∧ n.log.length ≤ 2 * 2 ^ c.lgE + d ∧ (∀ e ∈ n.log, e.2.1.length ≤ c.cap ∧ e.2.2.length ≤ 2) ∧
  (∀ u ∈ n.now :: n.undo, ∀ p ∈ u.fr.getLeft?, p.length ≤ c.dj) ∧ ∀ l, let s := (n.view c).st; let m := (s.words ++ l.flatMap (·.2)).length; m ≤ 2 ^ 60 →
    ((tick c s n.now.len l).log E).length ≤ (l.length + 3) * (c.dj + 1) + if c.ep n.now.len < c.ep (n.now.len + 1) then 130 * (m + 2) else 0
/-- Joining at height len from UNTRUSTED data: the entry g of the last epoch, and the stamps' lists since then, block by block. -/
def join (len : Nat) (pool : Int) (g : W) (ls : List (List (List W))) : Pg Nd := do
  let t := (len / 2 ^ c.lgE - 1) * 2 ^ c.lgE; need (t + ls.length = len ∧ (t ≠ 0 ∨ g = (← h .ep [0, num 0])))
  ls.foldlM (fun n l => do
    need ((l.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj); let s ← tick c (n.view c).st n.now.len (← l.mapM fun w => do pure (← name c .tg w, w))
    pure ⟨⟨n.now.len + 1, s.a, s.lo, s.fr, pool⟩, [], (n.now.len, s.words, s.seen) :: n.log⟩)
    ⟨⟨t, g, g, (← add c g (.inl [])).2, pool⟩, [], [(t, [], [(c.ep t, g)])]⟩
/-- TRUSTED: height, last anchor (the header's word, but right after a seam, where that is final(e)), pool; coins come by replay.
True data pass; whatever passes, the node then judges all later blocks as forget does, or the logs show a pair.
A joined node is outside Reach: no undo, sizes or cost are claimed for it. -/
def Joins : Prop := ∀ c acc d E bs v, c.Ok → (forget c (histFile c) acc bs).run E = some v → let j := join c v.ch.len v.ch.pool
  (∃ g n, (j g ((v.arch.drop ((v.ch.len / 2 ^ c.lgE - 1) * 2 ^ c.lgE)).map (·.map (·.2)))).run E = some n ∧ n.now.a = v.st.a) ∧
  ∀ g ls n, (j g ls).run E = some n → n.now.a = v.st.a → Pair E ((forget c (histFile c) acc bs).log E ++ (j g ls).log E) ∨ ∀ ss : List Str,
    ((ss.foldlM (fun (x : Nd × List (W × W)) s => do let y ← x.1.on c acc d s; pure (y.1, x.2 ++ y.2)) (n, v.owed)).run E).map
    (fun x : Nd × _ => (x.1.now.pool, x.2)) = ((ss.foldlM (onto c _ acc) v).run E).map fun u => (u.ch.pool, u.owed)
/-- Node, coin set and the D that an extractor hands over give Safe's claims (not Coined's) on the chain held, and its pool (q: D and names run). -/
def Stands : Prop := ∀ c E acc d bs k n D N q iss, c.Ok → Reach c acc d E bs k n → (world c (histFile c) acc [] D N).run E = some q →
  (∀ v ∈ (forget c (histFile c) acc bs).run E, Extracted { q with owed := v.owed } acc bs) → ((coins iss bs []).run E).isSome →
  let K := (forget c (histFile c) acc bs).log E ++ (stamps c (histFile c) D).log E ++ (coins iss bs []).log E; let L := (world c (histFile c) acc bs D N).log E
  Pair E K ∨ Slip K ∨ Pair E L ∨ Slip L ∨ ∃ r B, (world c (histFile c) acc bs D N).run E = some r ∧ r.ch.pool = n.now.pool ∧
    r.ch.all = (mined bs).map (fun t => (t.1, t.2.body)) ∧ Funds c E L r B ∧ Kept c E r B ∧ (Forge L r N.safe ∨ Auth c E L r N.safe B)
end PrimeDesign.PrunedValidator
