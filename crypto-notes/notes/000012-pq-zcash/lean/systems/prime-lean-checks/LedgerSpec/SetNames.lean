import LedgerSpec.Primitives
/-! Dials; names of sets; set tests. -/
namespace PrimeDesign
/-- Epochs of 2^lgE blocks; ch words a chunk; dl, dj: depths of a list (at most) and of the tree of positions;
hold: blocks before an epoch's anchors may be named; cap: bytes a block. X: set tests are exact. cb, cd, lv, cls serve
the history with builders (cb, cd also widen the bounds of Live and Synced). -/
structure Cfg where (lgE ch dl cb cd dj lv hold cap : Nat) (cls : W → W → W) (X : Bool)
def Cfg.real : Cfg := ⟨12, 16, 9, 8, 2, 20, 4, 10, 2000000, mul, true⟩
def Cfg.toy : Cfg := ⟨2, 2, 5, 2, 1, 6, 1, 1, 2000000, mul, false⟩
variable (c : Cfg)
/-- Places in the longest list (8,192). -/
def Cfg.room : Nat := c.ch * 2 ^ c.dl
def Cfg.emax : Nat := 2 ^ (32 - c.lgE) - 1
/-- The dials for which the claims are made. -/
def Cfg.Ok : Prop := c.lgE ≤ 32 ∧ 0 < c.ch ∧ c.room ≤ 2 ^ 16 ∧ c.cb ≤ 32 ∧
  (0 < c.lv ∧ c.dj ≤ 64) ∧ c.hold < 2 ^ c.lgE ∧ c.cd ≤ c.dl ∧ c.lgE + 2 ≤ c.dj ∧ 2000000 ≤ c.cap ∧ c.cap ≤ 2 ^ 25
/-- The epoch of a block. -/
def Cfg.ep (ht : Nat) : Nat := ht / 2 ^ c.lgE
/-- Block ht may name an anchor of the last epoch, or, after the hold, of its own. -/
def Cfg.names (ht e : Nat) : Bool := c.ep ht ≤ e + 1 ∧ (e < c.ep ht ∨ c.hold ≤ ht % 2 ^ c.lgE)
/-- The full binary tree of depth d whose leaves take s items each. -/
def tree {α : Type} (t : Tag) (leaf : List α → Pg W) (s : Nat) : Nat → List α → Pg W
  | 0, l => leaf l
  | d + 1, l => do h t [← tree t leaf s d (l.take (s * 2 ^ d)), ← tree t leaf s d (l.drop (s * 2 ^ d))]
/-- The root above x at place i; siblings from the top down. -/
def path (t : Tag) (x : W) (i : Nat) : List W → Pg W
  | [] => pure x
  | s :: r => do let w ← path t x i r; h t (if i.testBit r.length then [s, w] else [w, s])
/-- The least d with n ≤ 2^d. -/
def lg (n : Nat) : Nat := (2 * n - 1).log2
inductive Kind | tg | act | anc | wd deriving DecidableEq
def Kind.w : Kind → W | tg => 0 | act => 1 | anc => 2 | wd => 3
/-- The tree on 2^d full chunks. -/
def chunks (d : Nat) (l : List W) : Pg W := do need (l.length = c.ch * 2 ^ d); tree .nd (h .ch) c.ch d l
/-- All preimages under a name: a list (every place, zeros too), a join, a bank. -/
inductive Op | list (k : Kind) (l : List W) | join (a b : Op) | cells (l : List (List W))
def Op.name : Op → Pg W
  | list k l => do let d := lg (l.length / c.ch); need (d ≤ c.dl); h .list [k.w, num d, ← chunks c d l]
  | join a b => do h .jn [← a.name, ← b.name]
  | cells l => do need (l.length = 2 ^ c.cb); tree .bn (fun l => chunks c c.cd l.flatten) 1 c.cb l
def nz (l : List W) : List W := l.filter (· ≠ 0)
def Op.mem : Op → List W | list _ l => nz l | join a b => a.mem ++ b.mem | cells l => nz l.flatten
/-- l, then zeros up to the least depth. The canonical L(kind; l). -/
def fill (l : List W) : List W := l ++ .replicate (c.ch * 2 ^ lg ((l.length + c.ch - 1) / c.ch) - l.length) 0
def name (k : Kind) (l : List W) : Pg W := do need (l.Pairwise (· < ·) ∧ 0 ∉ l); (Op.list k (fill c l)).name c
def sorted (l : List W) : List W := l.mergeSort (· ≤ ·)
/-- A chunk, its place and siblings in its tree; then place and siblings in what is above (joins, or a bank). -/
structure Pth where (chunk : List W) (i : Nat) (sibs : List W) (j : Nat) (up : List W)
def Pth.root (p : Pth) (x : W) : Pg W := do need (x ≠ 0 ∧ x ∈ p.chunk ∧ p.chunk.length = c.ch); path .nd (← h .ch p.chunk) p.i p.sibs
/-- The name that holds x by this path. -/
def Pth.name (p : Pth) (k : Kind) (x : W) : Pg W := do
  need (p.sibs.length ≤ c.dl ∧ p.up.length ≤ c.dj); path .jn (← h .list [k.w, num p.sibs.length, ← p.root c x]) p.j p.up
/-- The chain s extended by l; s(e; l). -/
def chain (s : W) (l : List W) : Pg W := l.foldlM (fun s x => h .sq [s, x]) s
def seq (e : Nat) (l : List W) : Pg W := do chain (← h .s0 [num e]) l
/-- A part of a set test: one word, or a name opened whole. Parts put together, 2^15 at most. -/
inductive Part | word (w : W) | set (n : W) (o : Op)
def Part.mem : Part → List W | word w => nz [w] | set _ o => o.mem
def Part.key : Part → Pg (List W) | word w => pure [0, w] | set n o => do need ((← o.name c) = n); pure [1, n]
def cat (p q : List Part) : Pg (List Part) := do need ((p ++ q).length ≤ 2 ^ 15); pure (p ++ q)
def lst (k : Kind) (n : W) (l : List W) : Part := .set n (.list k l)
/-- F = K[y] / (y^3 + y + 1) over K = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1); limb i (64 bits) is the coefficient of y^i. -/
def fmul (a b : BitVec 192) : BitVec 192 := let p := fun i j => gmul 0x1b (a.extractLsb' (64 * i) 64) (b.extractLsb' (64 * j) 64)
  (p 0 2 ^^^ p 1 1 ^^^ p 2 0 ^^^ p 2 2) ++ (p 0 1 ^^^ p 1 0 ^^^ p 1 2 ^^^ p 2 1 ^^^ p 2 2) ++ (p 0 0 ^^^ p 1 2 ^^^ p 2 1)
/-- The product of 1 + lo(a) lo(x) + lo(b) hi(x) in F; lo is the three low limbs of the swapped word, hi the fourth. -/
def prod (a b : W) (l : List W) : BitVec 192 := let a := swap a; let b := swap b
  (l.map swap).foldl (fun r (x : W) => fmul r (1 ^^^ fmul (a.setWidth 192) (x.setWidth 192) ^^^ fmul (b.setWidth 192) ((x >>> 192).setWidth 192))) 1
/-- mem L = mem R: exactly with X, else by products at coins that hash every name and word (ctx is any word; the two lists are logged). -/
def same (ctx : W) (L R : List Part) : Pg Unit := if c.X then do
  let _ ← (L ++ R).mapM (·.key c); need ((L.flatMap (·.mem)).Perm (R.flatMap (·.mem))) else do
  let a ← h .zeta (ctx :: num L.length :: (← (L ++ R).mapM (·.key c)).flatten); let b ← h .z2 [a]
  let l := L.flatMap (·.mem); let r := R.flatMap (·.mem)
  need (l.length ≤ 2 * c.room ∧ r.length ≤ 2 * c.room ∧ prod a b l = prod a b r)
  .say l r (pure ())
/-- A name one level open; the empty tree; r of depth d raised by empty siblings. Sub.root: a tree of depth e that
holds one named list (raised, or lowered past empty halves), or the given words. -/
def top (k : Kind) (d : Nat) (r : W) : Pg W := do need (d ≤ c.dl); h .list [k.w, num d, r]
def void : Nat → Pg W | 0 => h .ch (.replicate c.ch 0) | d + 1 => do let v ← void d; h .nd [v, v]
def raise (r : W) (d : Nat) : Nat → Pg W | 0 => pure r | n + 1 => do h .nd [← raise r d n, ← void c (d + n)]
structure Sub where (d e : Nat) (r : W) (l : List W)
def Sub.root (x : Sub) (k : Kind) : List Part → Pg W
  | [.set n _] => do let b := min x.d x.e; need (n = (← top c k x.d (← raise c x.r b (x.d - b)))); raise c x.r b (x.e - b)
  | ps => do need ((nz x.l).Perm (← ps.mapM fun | .word w => pure w | _ => .fail)); chunks c x.e x.l
end PrimeDesign
