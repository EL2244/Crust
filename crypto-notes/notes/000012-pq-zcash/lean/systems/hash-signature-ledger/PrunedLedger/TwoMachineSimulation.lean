import PrunedLedger.HidingMoves
/-! Definitions for the simulation theorem with Leak and Sim as two machines. -/
namespace PrunedLedger.Split
open Hide
variable (P : Params) (S : Scheme Nat) {U : Nat} {α β : Type}

/-! ## What Leak outputs: messages on nodes (Msg), and at the end of a move a shape -/
/-- signed: the last two words are r and msg; form: c descriptors and m pairs come first -/
inductive Shape | refuse | verdict (b : Bool) | words | signed
  | form (n : Nat) (vb : Int) (id : Nat) (ext memo : List Nat) (ℓ e fee c m : Nat)

/-! ## Sim: it holds the programmed points g, the box B and the words of this move -/
def pairUp : Nat → List Nat → List (Nat × Nat) | m + 1, a :: b :: l => (a, b) :: pairUp m l | _, _ => []
def build (B : Box) (l : List Nat) : Shape → Reply × Box
  | .refuse => (.refuse, B) | .verdict b => (.words [b.toNat], B) | .words => (.words l, B)
  | .signed => let k := l.length - 2; (.words (l.take k ++ [S.sign (l.getD k 0) (l.getD (k + 1) 0)]), B)
  | .form n vb id ext memo ℓ e fee c m => let t := l.drop (c + 2 * m); let an := t.getD 1 0
    let Y : Form := ⟨⟨n, vb, id, ext, memo, l.take c⟩, ℓ, e, pairUp m (l.drop c), fee, t.getD 0 0⟩
    let js := List.range Y.eff.c
    (.form Y an, ⟨js.map (Y.inst P an) ++ B.v, js.map (fun j => (Y.eff.a j, j, t.getD 2 0)) ++ B.s⟩)
def answers (g : Table Tag) : List Call → (List Nat → O Tag) → O Tag
  | [], k => k [] | c :: D, k => LeakSimulator.H g (.call c.1 c.2) fun v => answers g D fun vs => k (v :: vs)
def tableH (D : List Call) (vs : List Nat) : Hash Nat := fun t a => ((D.zip vs).lookup (t, a)).getD 0

/-! ## Leak -/
/-- say: a message, and the word that Sim then holds; peek: a look at Sim's H, unseen; coin: a draw -/
inductive LK (α : Type) | ret (a : α) | say (m : Msg Tag) (k : Nat → LK α) | peek (p : K Tag Nat) (k : Nat → LK α)
  | coin (k : Nat → LK α)
/-- the nodes that are not open, and the index for the next new node -/
structure LS where (tab : List (K Tag Ref × Ref)) (next : Nat)
def LS.put (s : LS) (i v : Nat) : LS := ⟨s.tab.map fun e => (e.1.map (Ref.put i v), e.2.put i v), s.next⟩
def nodeL (c : K Tag Ref) (s : LS) (k : Ref → LS → LK α) : LK α := match c.plain with
  | some p => .peek p fun v => k (.w v) s
  | none => match s.tab.lookup c with
    | some r => k r s | none => k (.s s.next) ⟨(c, .s s.next) :: s.tab, s.next + 1⟩
mutual
def evL : T → LS → (Ref → LS → LK α) → LK α
  | .w n, s, k => k (.w n) s | .atom i, s, k => nodeL (.atom i) s k
  | .h t a, s, k => evLs a s fun rs s => nodeL (.call t rs) s k
def evLs : List T → LS → (List Ref → LS → LK α) → LK α
  | [], s, k => k [] s | x :: a, s, k => evL x s fun r s => evLs a s fun rs s => k (r :: rs) s
end
def settleL : Nat → LS → (LS → LK α) → LK α
  | 0, s, k => k s
  | n + 1, s, k => match pick s.tab with
    | none => k s
    | some (p, .w v, l) => .say (.opens p v) fun _ => settleL n ⟨l, s.next⟩ k
    | some (p, .s i, l) => .peek p fun v => settleL n (LS.put ⟨l, s.next⟩ i v) k
/-- honest code on terms; it does not read the words that are shown -/
inductive Pm (α : Type) | ret (a : α) | shw (x : T) (k : Pm α) | dec (x : T) (k : Nat → Pm α)
  | test (x y : T) (k : Bool → Pm α)
def leak : Pm α → LS → LK (α × LS)
  | .ret a, s => .ret (a, s)
  | .shw x k, s => evL x s fun r s => match r with
    | .w v => .say (.old v) fun _ => leak k s
    | .s i => .say .new fun v => settleL s.tab.length (s.put i v) (leak k)
  | .dec x k, s => evL x s fun r s => match r with
    | .w v => leak (k v) s
    | .s i => .coin fun v => settleL s.tab.length (s.put i v) (leak (k v))
  | .test x y k, s => evL x s fun r s => evL y s fun r' s => leak (k (r = r')) s
def graft : Play Tag → (Bool → Pm α) → Pm α
  | .ret b, f => f b | .test x y k, f => .test x y fun r => graft (k r) f
  | .shw x k, f | .dec x k, f => .dec x fun v => graft (k v) f
  | .ask t a k, f => .dec (.h t (a.map .w)) fun v => graft (k v) f
/-- a verdict of okT, acceptT or proveT (they only test) -/
def verdict (m : M Bool) : (Bool → Pm α) → Pm α := graft (m .ret)
def shows (l : List T) (a : α) : Pm α := l.foldr .shw (.ret a)
def decs : List T → (List Nat → Pm α) → Pm α
  | [], k => k [] | x :: l, k => .dec x fun v => decs l fun vs => k (v :: vs)
def moveL (rs : List Nat) (h : Hon U T) (m : Move U) : Pm (Shape × Hon U T) :=
  let E := envT S rs
  match m with
  | .credit a k N ch => verdict (acceptT P (E.K a) ch k (N.get P E h)) fun b => .ret (.verdict b, h)
  | .plan a q z => let q := q.get P E h; let co := coin .h (E.K a) q (z.get E)
    verdict (okT P (E.K a) q) fun b => if z.Allowed h a ∧ b then .dec (co 7 0) fun mask =>
      decs ((List.range q.n).map (co 0)) fun ord => .ret (.words, h.add E a q z (decT mask ord))
    else .ret (.refuse, h)
  | .release p ch ℓ fee => match h.plans[p]? with
    | none => .ret (.refuse, h)
    | some e => let x := e.eff P E; let ps := e.pairs P E (ep P ℓ)
      verdict (proveT P E e ch ℓ fee) fun b => if Rules P ch ∧ b then
        shows (x.A ++ ps.flatMap (fun p => [p.1, p.2]) ++
            [((e.change P E fee).tri .h).cm .h, anchorT P (ch.take ℓ), x.tx .h])
          (.form x.n x.vb x.id x.ext x.memo ℓ (ep P ℓ) fee x.A.length ps.length, h)
      else .ret (.refuse, h)
  | m => match m.shows P E h with
    | none => .ret (.refuse, h)
    | some (l, none) => shows l (.words, m.after h)
    | some (l, some e) => shows (l ++ [sigKey .h (E.sk e.a), (e.plan P E).run.msg .h]) (.signed, m.after h)

/-! ## The two together -/
/-- the channel: Sim hears each message and keeps the words of shown nodes in l -/
def LK.run : LK α → Table Tag → List Nat → (α → Table Tag → List Nat → O Tag) → O Tag
  | .ret a, g, l, f => f a g l
  | .say m k, g, l, f => LeakSimulator.hear g m fun v g => (k v).run g (match m with | .opens .. => l | _ => l ++ [v]) f
  | .peek p k, g, l, f => LeakSimulator.H g p fun v => (k v).run g l f
  | .coin k, g, l, f => .coin fun v => (k v).run g l f
/-- Moves go to Leak (state rs, h, s); calls of H and the box go to Sim (state g, B), which replies. -/
def world (rs : List Nat) : Adv U → Hon U T → LS → Table Tag → Box → O Tag
  | .out b, _, _, _, _ => .ret b
  | .ask c k, h, s, g, B => LeakSimulator.H g (.call c.1 c.2) fun v => world rs (k v) h s g B
  | .boxV x w D k, h, s, g, B => answers g D fun vs => world rs k h s g (B.addV P (tableH D vs) x w D)
  | .boxS x w D k, h, s, g, B => answers g D fun vs => world rs k h s g (B.addS P S (tableH D vs) x w D)
  | .look k, h, s, g, B => world rs (k B) h s g B
  | .move m k, h, s, g, B => (leak (moveL P S rs h m) s).run g [] fun o g l =>
      world rs (k (build P S B l o.1.1).1) o.1.2 o.2 g (build P S B l o.1.1).2
def seeds (U : Nat) : Pm (List Nat) := decs ((List.range U).map fun a => sigKey .h (.atom (2 * a))) .ret
/-- Sim with Leak; Leak first draws each r -/
def simulated (A : Adv U) : O Tag := (leak (seeds U) ⟨[], 0⟩).run (fun _ => none) [] fun o g _ =>
  world P S o.1 A ⟨[], [], []⟩ o.2 g ⟨[], []⟩

/-! The same as one play; only the counters Q, Z are read from it. -/
def Pm.play : Pm α → List Nat → (α → List Nat → Play Tag) → Play Tag
  | .ret a, l, f => f a l | .shw x k, l, f => .shw x fun v => k.play (l ++ [v]) f
  | .dec x k, l, f => .dec x fun v => (k v).play l f | .test x y k, l, f => .test x y fun r => (k r).play l f
def gameS (rs : List Nat) : Adv U → Hon U T → Box → Play Tag
  | .out b, _, _ => .ret b
  | .ask c k, h, B => .ask c.1 c.2 fun v => gameS rs (k v) h B
  | .boxV x w D k, h, B => askAll D fun H => gameS rs k h (B.addV P H x w D)
  | .boxS x s D k, h, B => askAll D fun H => gameS rs k h (B.addS P S H x s D)
  | .look k, h, B => gameS rs (k B) h B
  | .move m k, h, B => (moveL P S rs h m).play [] fun o l => gameS rs (k (build P S B l o.1).1) o.2 (build P S B l o.1).2
def playS (A : Adv U) : Play Tag := (seeds U).play [] fun rs _ => gameS P S rs A ⟨[], [], []⟩ ⟨[], []⟩
end PrunedLedger.Split
