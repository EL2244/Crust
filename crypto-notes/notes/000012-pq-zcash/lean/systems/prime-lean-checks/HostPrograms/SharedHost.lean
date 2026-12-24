import LedgerSpec.Derivations
import LedgerSpec.Consensus
/-! Host code, shared part: derivation trees, builders, services. -/
namespace PrimeDesign
variable (c : Cfg) {Hi : Hist}
/-- p, cut after n events. -/
def cap {α : Type} : Pg α → Nat → Pg α
  | .done a, _ => .done a | .fail, _ => .fail | _, 0 => .fail
  | .ask u k, n + 1 => .ask u fun w => cap (k w) n | .sig a y m g k, n + 1 => .sig a y m g (cap k n) | .say l r k, n + 1 => .say l r (cap k n)
/-- An absent child, a node that is there already, a new node. -/
inductive Tr (Hi : Hist) | nil | old (i : Nat) | node (w : Wit Hi) (l r : Tr Hi)
def Tr.ev (ob : Nat → Option (Obj Hi)) : Tr Hi → Pg (Option (Obj Hi))
  | nil => pure none
  | old i => do pure (some (← get (ob i)))
  | node w l r => do let x ← l.ev ob; let y ← r.ev ob; pure (some (← step c w x y))
/-- The nodes, placed from n on, and the place of the root. -/
def Tr.flat : Tr Hi → Nat → Dag Hi × Option Nat
  | nil, _ => ([], none)
  | old i, _ => ([], some i)
  | node w l r, n => let x := l.flat n; let y := r.flat (n + x.1.length); (x.1 ++ y.1 ++ [(w, x.2, y.2)], some (n + x.1.length + y.1.length))
abbrev Bld (Hi : Hist) := Pg (Tr Hi × Option (Obj Hi))
def Bld.nil : Bld Hi := pure (.nil, none)
/-- Build both children, then the witness from their objects, then run the step. -/
def node (wit : Option (Obj Hi) → Option (Obj Hi) → Pg (Wit Hi)) (l r : Bld Hi) : Bld Hi := do
  let x ← l; let y ← r; let w ← wit x.2 y.2; let o ← step c w x.2 y.2; pure (.node w x.1 y.1, some o)
/-- The name of l in any order. -/
def nm (k : Kind) (l : List W) : Pg W := (Op.list k (fill c l)).name c
/-- Siblings of leaf i, from the top. -/
def sibs {α : Type} (t : Tag) (leaf : List α → Pg W) (s : Nat) (i : Nat) : Nat → List α → Pg (List W)
  | 0, _ => pure []
  | d + 1, l => if i.testBit d then do pure ((← tree t leaf s d (l.take (s * 2 ^ d))) :: (← sibs t leaf s i d (l.drop (s * 2 ^ d))))
    else do pure ((← tree t leaf s d (l.drop (s * 2 ^ d))) :: (← sibs t leaf s i d (l.take (s * 2 ^ d))))
/-- A child and the witness that goes with it. -/
structure Svc (Hi : Hist) where (b : Bld Hi) (w : Option (Obj Hi) → Pg Hi.Wt)
/-- What a host does with history, from the archive and the validator's state. now: the epoch of spends; tip e: the anchor of epoch e to which all is
lifted; lift e a b: b, at a, moved to tip e (any number of lift steps); born cm e0; absent, member R x e. -/
structure HHost (Hi : Hist) where
  now : Hi.St → Nat
  tip : Hi.St → Nat → W
  lift : List (List (W × List W)) → Hi.St → Nat → W → Bld Hi → Bld Hi
  born : List (List (W × List W)) → Hi.St → W → Nat → Pg Hi.Wt
  (absent member : List (List (W × List W)) → Hi.St → W → W → Nat → Svc Hi)
/-- In the hold, at height n, all is done in the epoch before. -/
def HHost.held (K : HHost Hi) (n : Nat) : HHost Hi :=
  { K with now := fun s => if K.now s = c.ep n ∧ n % 2 ^ c.lgE < c.hold ∧ 0 < c.ep n then c.ep n - 1 else K.now s }
/-- All calls of a block of one stamped transaction; gives cT and the name of the words. -/
def one (Hi : Hist) (s : Hi.St) (ht : Nat) (a : W) (b : Body) (sg : List Str) : Pg (W × W) := do
  let _ ← (Tx.mk b sg none).ok
  let e ← get ((Hi.seen s).find? (·.2 = a))
  let n ← name c .tg (sorted b.words)
  let Y ← name c .wd [← b.word c e.1]
  let _ ← Hi.tick s ht [(n, sorted b.words)]
  pure (n, Y)
end PrimeDesign
