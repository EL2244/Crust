import Isa.Sym.Exec
/-!
# The executor with callees that are known by a relation only

The functions whose numbers are in `rel` need not be functions of their inputs.  Each is called at most once.
The discipline of the stack (`stepP`) applies as in `check`.
-/
namespace Isa.Sym
open Core X86

def Trie.all {α : Type} (f : α → Bool) : Trie α → Bool
  | .nil => true
  | .node v l r => v.all f && l.all f && r.all f

def slicesBelow (k : Nat) (l : List Slice) : Bool := l.all (·.src.lt k)

/-- The value names nodes below `k` only. -/
def SV.below (k : Nat) : SV → Bool
  | .n i => i < k
  | .cat l => slicesBelow k l
  | .lazy _ x y z => slicesBelow k x && slicesBelow k y && slicesBelow k z
  | _ => true

def notCall (f : Nat) : Stmt → Bool
  | .app g _ _ => g != f
  | _ => true

/-- The call of `u` is the first of its function, and nothing depends on later nodes. -/
def freshCall (g : Cfg) (u : Use) (S : St) : Bool :=
  let μ := basesOf g u S
  match matchPre g u.c μ S.regs S.mem u.c.pre Trie.empty S.B with
  | none => false
  | some (a, B) =>
    match argAtoms a u.nArg 0 B with
    | none => false
    | some (args, B) =>
      match addLeaks (u.c.pub.map fun i => (a.get i).getD .poison) S.leaks B with
      | none => false
      | some (_, B) =>
        S.regs.all (·.below B.next) && S.mem.cells.all (·.all (·.1.1.below B.next)) && a.all (·.below B.next) &&
        args.all (·.lt B.next) && B.rev.all fun e => notCall u.f e.2 && e.2.atoms.all (·.lt e.1)

def stepR (g : Cfg) (uses : Trie (List Use)) (rel : List Nat) (S : St) : Option St :=
  match S.rip with
  | .code i =>
    match (uses.get i).bind (pickUse g S) with
    | some u => if u.c.entry = i ∧ (u.f ∈ rel → freshCall g u S = true) then stepUse g u S else none
    | none =>
      match g.code.get i with
      | none => none
      | some ins =>
        match sem ins with
        | none => none
        | some μ => stepMicro g i μ S
  | _ => none

def runR (g : Cfg) (uses : Trie (List Use)) (rel : List Nat) : Nat → St → Option St
  | 0, S => some S
  | n + 1, S =>
    match stepR g uses rel S with
    | none => none
    | some S' => runR g uses rel n S'

/-- `stepR` with the discipline of the stack, as `stepP`. -/
def stepRP (g : Cfg) (uses : Trie (List Use)) (rel : List Nat) (S : St) (G : Guard) : Option (St × Guard) :=
  match S.rip with
  | .code i =>
    match (uses.get i).bind (pickAt g S) with
    | some (u, μ) =>
      if u.c.entry = i ∧ (u.f ∈ rel → freshCall g u S = true) then
        match stepUseAt g u μ S with
        | none => none
        | some S' => guardWith S S' G fun b sp sp' => guardUse g S S' b sp sp' G u μ
      else none
    | none =>
      match g.code.get i with
      | none => none
      | some ins =>
        match sem ins with
        | none => none
        | some μ =>
          match stepMicro g i μ S with
          | none => none
          | some S' => guardWith S S' G fun b sp sp' => guardInstr g i S S' b sp sp' G ins.mn μ
  | _ => none

/-- A step; if it is refused and no contract applies, once more after unreliable bytes have been forgotten (`stepG`). -/
def stepRG (g : Cfg) (uses : Trie (List Use)) (rel : List Nat) (S : St) (G : Guard) : Option (St × Guard) :=
  match stepRP g uses rel S G with
  | some x => some x
  | none =>
    match S.rip with
    | .code i => if ((uses.get i).bind (pickAt g S)).isSome then none else stepRP g uses rel (G.prepare g S) G
    | _ => none

def runRG (g : Cfg) (uses : Trie (List Use)) (rel : List Nat) : Nat → St → Guard → Option (St × Guard)
  | 0, S, G => some (S, G)
  | n + 1, S, G =>
    match stepRG g uses rel S G with
    | none => none
    | some x => runRG g uses rel n x.1 x.2

def checkR (p : Program) (j : Job) (rel : List Nat) : Option (Contract × Fn) :=
  if j.regions.all (fun r => Nat.ble p.data.length r.base) then
    match j.init p with
    | none => none
    | some S =>
      match runRG ({ j with uses := [] }.cfg p) (usesTrie j.uses) rel j.steps S (.init j S) with
      | none => none
      | some x =>
        match j.finishG x with
        | some r => if small p r.1 then some r else none
        | none => none
  else none

end Isa.Sym
