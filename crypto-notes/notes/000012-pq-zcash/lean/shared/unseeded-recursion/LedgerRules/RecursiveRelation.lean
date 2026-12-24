import Radius
import LedgerRules.RecursiveNode
import LedgerRules.SafeBase
/-! The recursive back end: the relation of its stamp nodes, the statement, derivations as lists of steps.
    Each gadget gives its value and the calls that it hashes. -/
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe
abbrev tsn := 1031
abbrev tls := 1034
/-- joins and elements under sn, lists under ls -/
def tg (g : Bool) : Nat := if g then tls else tsn
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
def sn (a b : W) : W := o.H tsn [a, b]
def ls (a b : W) : W := o.H tls [a, b]
abbrev Cs (W : Type) := List (Call W)
/-- one level of a tree; a false bit (d if none is left) keeps the left child; dup: a lone last node is doubled, else kept -/
def level (dup d : Bool) : List W → List Bool → List W × List Bool × Cs W
  | a :: b :: r, j => let y := level dup d r j.tail; ((if j.headD d then sn o a b else a) :: y.1, y.2.1, (tsn, [a, b]) :: y.2.2)
  | [a], j => if dup then ([sn o a a], j, [(tsn, [a, a])]) else ([a], j, [])
  | [], j => ([], j, [])
def tree (dup d : Bool) : Nat → List W → List Bool → W × Cs W
  | n + 1, a :: b :: r, j => let y := level o dup d (a :: b :: r) j; let t := tree dup d n y.1 y.2.1; (t.1, y.2.2 ++ t.2)
  | _, l, _ => (l.headD (zero o), [])
def full (dup : Bool) (l : List W) : W × Cs W := tree o dup true l.length l []
def chain : W → List (W × Bool) → W × Cs W
  | x, [] => (x, [])
  | x, v :: r => let y := chain (if v.2 then ls o x v.1 else x) r; (y.1, (tls, [x, v.1]) :: y.2)
def pair (v : W) (s : Bool × W) : List W := if s.1 then [s.2, v] else [v, s.2]
/-- the nodes above v; a level = tag bit, side, sibling -/
def ups : W → List (Bool × Bool × W) → List W × Cs W
  | v, [] => ([v], [])
  | v, s :: p => let y := ups (o.H (tg s.1) (pair v s.2)) p; (v :: y.1, (tg s.1, pair v s.2) :: y.2)
structure Slot (W : Type) where
  on : Bool
  v : W
  p : List (Bool × Bool × W)
  stop : List Bool
def Slot.ok (lax : Bool) (d : Nat) (u : W) (s : Slot W) : Bool :=
  s.p.length == d && s.stop.length == d + 1 && (s.stop.count true == 1 || lax && s.stop.contains true) && (s.stop.zip (ups o s.v s.p).1).all fun y => !y.1 || y.2 == u
structure Pop (W : Type) where
  (a b e : Bool)      -- pop A, pop B, emit
  (p v q : W)
def walk (lax e0 e1 : Bool) : List (Pop W) → W → W → W → Bool
  | [], a, b, c => (lax || !(e0 && e1)) && c == if e0 then a else if e1 then b else zero o
  | y :: r, a, b, c => (lax || !(y.a && y.b)) && (!y.a || a == ls o y.p y.v) && (!y.b || b == ls o y.p y.v) && (!y.e || (y.a != y.b && c == ls o y.q y.v)) &&
      walk lax e0 e1 r (if y.a then y.p else a) (if y.b then y.p else b) (if y.e then y.q else c)
def walkC (l : List (Pop W)) : Cs W := l.flatMap fun y => [(tls, [y.p, y.v]), (tls, [y.q, y.v])]
/-- a list opened from its end while the bits stay set -/
def unOk : Bool → W → List (Bool × W × W) → Bool
  | _, _, [] => true
  | g, x, y :: r => (!y.1 || (g && x == ls o y.2.1 y.2.2)) && unOk y.1 y.2.1 r
def copies (n : Nat) : List W → List (W × Bool) → W → W × Bool × Cs W
  | [], _, u => (u, true, [])
  | f :: r, l, u => let c := chain o f (l.take n); let y := copies n r (l.drop n) c.1; (y.1, f == u && y.2.1, c.2 ++ y.2.2)
structure Kid (W : Type) where
  (t ctx : W)
  lift : Nat      -- a word: not 0 asks for the lift, not 1 for the same anchor or 0
  (free on : Bool)
  p : Path W Bool
  un : List (Bool × W × W)
/-- lax: several stop, pop or end bits may be set -/
structure Cfg where
  (k slots depth un walk : Nat)
  lax : Bool := false
structure Wit (W : Type) where
  (x rt hr sp u out : W)
  e : U
  kids : List (Kid W)
  join : List Bool
  (ch e0 e1 : Bool)
  slots : List (Slot W)
  frm : List W
  walk : List (Pop W)
variable (g : Cfg) (w : Wit W)
def Wit.lw (q : Kid W) : LWit W U Bool := ⟨q.ctx, w.e, w.rt, w.hr, w.sp, q.p⟩
def Kid.ok (r : W) (q : Kid W) : Bool := r == o.H DomainTagNumber.it [q.t, q.ctx] && (q.lift == 0 || unlift o P w.x [w.lw q] == some q.ctx) &&
  (q.lift == 1 || q.ctx == if q.free then zero o else w.x) && q.p.length == P.lgE + 2 && q.un.length == g.un && unOk o true q.t q.un
def Kid.val (q : Kid W) : W × Cs W := if g.un = 0 then (q.t, []) else full o true (q.un.map fun y => if y.1 then y.2.2 else zero o)
def Kid.calls (q : Kid W) : Cs W := (DomainTagNumber.it, [q.t, q.ctx]) :: (q.un.map fun y => (tls, [y.2.1, y.2.2])) ++ (q.val o g).2
def Wit.ts : List W := w.kids.map fun q => (q.val o g).1
def Wit.walks (a b : W) : Bool := w.walk.length == g.walk && RecursiveRows.walk o g.lax w.e0 w.e1 w.walk a b w.out
/-- the children joined -/
def Wit.top : W × Cs W :=
  let t := if 0 < g.walk ∧ g.slots = 0 then (w.out, []) else tree o false false g.k (w.ts o g) w.join
  if rung(32, 8) < g.k ∨ g.k = 4 then let c := chain o (zero o) ((w.ts o g).zip (w.kids.map (·.on))); (if w.ch then c.1 else t.1, t.2 ++ c.2) else t
def Wit.sv : List (W × Bool) := w.slots.map fun s => (s.v, s.on)
def Wit.B : W × Cs W := let b := w.sv.getD 1 (zero o, false); chain o (if b.2 then b.1 else zero o) (w.sv.drop 2)
def Wit.cp : W × Bool × Cs W := copies o (g.slots / g.k) w.frm w.sv (zero o)
def Wit.t : W := if g.slots = 0 then (w.top o g).1 else if 0 < g.walk then w.out else (w.cp o g).1
def Wit.ok (rs : List W) : Bool := rs.length == g.k && w.kids.length == g.k && ((rs.zip w.kids).all fun y => y.2.ok o P g w y.1) &&
  if g.slots = 0 then g.walk == 0 || w.walks o g ((w.ts o g).getD 0 (zero o)) ((w.ts o g).getD 1 (zero o))
  else w.u == (w.top o g).1 && w.slots.length == g.slots && w.slots.all (·.ok o g.lax g.depth w.u) &&
    if 0 < g.walk then w.walks o g (w.sv.getD 0 (zero o, false)).1 (w.B o).1 else w.frm.length == g.k && (w.cp o g).2.1
def anC (e : U) (rt hr sp : W) : Call W := (DomainTagNumber.an, [(val o).n e, rt, hr, sp])
def Wit.calls : Cs W := anC o w.e w.rt w.hr w.sp :: (DomainTagNumber.it, [w.t o g, w.x]) :: w.kids.flatMap (·.calls o g) ++ (w.top o g).2 ++
  (w.slots.flatMap fun s => (ups o s.v s.p).2) ++ (w.B o).2 ++ (w.cp o g).2.2 ++ walkC w.walk
def mg : Cfg := ⟨2, 0, 0, 0, 0, false⟩
def mv (n : Nat := 912) (lax := false) : Cfg := ⟨1, 18, 5, 0, n, lax⟩
def wr : Cfg := ⟨rung(64, 32), 0, 0, 0, 0, false⟩
def wc : Cfg := ⟨8, 2048, 24, 0, 0, false⟩

/-- An opened object: a V leaf, an S leaf, a node on the roots rs. -/
inductive Step (W : Type)
  | v (x : VPub W U Bool) (w : VWit W U Bool) | s (y : SPub W U) (w : SWit W U Bool) | n (g : Cfg) (rs : List W) (w : Wit W)
def dvC (x : VPub W U Bool) : Call W := (DomainTagNumber.DV, x.words (val o) 0)
def dsC (y : SPub W U) : Call W := (DomainTagNumber.DS, [y.A, y.m, (val o).n y.k, y.Ap])
def Step.pre : Step W → W × W
  | v x _ => (x.D (val o), x.anc) | s y _ => (itemS (val o) y, zero o) | n g _ w => (w.t o g, w.x)
def Step.root (s : Step W) : W := o.H DomainTagNumber.it [(s.pre o).1, (s.pre o).2]
def Step.calls : Step W → Cs W
  | v x w => [(DomainTagNumber.it, [x.D (val o), x.anc]), dvC o x, anC o w.e w.rt w.hr w.sp] | s y _ => [(DomainTagNumber.it, [itemS (val o) y, zero o]), dsC o y] | n g _ w => w.calls o g
def Step.ok (known : List W) : Step W → Bool
  | v x w => (R o P Hs Au (.v x) (.v [] w)).isSome | s y w => (R o P Hs Au (.s y) (.s w)).isSome | n g rs w => rs.all known.contains && w.ok o P g rs
/-- a finite derivation, newest step first -/
def valid : List (Step W) → Bool
  | [] => true
  | s :: r => s.ok o P Hs Au (r.map (·.root o)) && valid r

/-! The statement, as a node computes it. -/
def list (l : List W) : W × Cs W := chain o (zero o) (l.map (·, true))
def chunks (c : Nat) : Nat → List W → List (List W)
  | n + 1, a :: l => (a :: l).take (c + 1) :: chunks c n ((a :: l).drop (c + 1))
  | _, _ => []
def canon (c : Nat) : List W → W × Cs W
  | [a] => (a, [])
  | l => let p := (chunks c l.length l).map (list o); let t := full o false (p.map (·.1)); (t.1, p.flatMap (·.2) ++ t.2)
def word : Fact W → Call W
  | .v x => dvC o x | .s y => dsC o y | .d i ws => (i, ws)
def unit (fs : List (Fact W)) : W × Cs W := let c := fs.map (word o); let t := full o false (c.map fun a => o.H a.1 a.2); (t.1, c ++ t.2)
/-- the elements of a pack, one a bundle -/
def els (p : Pack W) : List (W × Cs W) := p.map fun y => unit o (y.1.facts o P y.2.2)
/-- the tree of a stamp: its parts (one in the pool), each a list of elements (cut into lists of c + 1); root = H_it(tree, anchor) -/
def parts (c : Nat) (ls : List (List W)) : W × Cs W := let p := ls.map (canon o c); let t := full o false (p.map (·.1)); (t.1, p.flatMap (·.2) ++ t.2)
end LedgerRules.RecursiveRows
