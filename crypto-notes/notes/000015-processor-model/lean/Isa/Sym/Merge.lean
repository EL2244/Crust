import Isa.Sym.ValidLemmas
/-!
# Joining the two outcomes of a branch on public data

Segment `A` follows the branch and assumes its condition, segment `B` does not and assumes the contrary.
Their join has one contract, no such assumption, and selects the results by the condition.
-/
namespace Isa.Sym

def isAssert : Stmt → Bool
  | .assert _ => true
  | _ => false

def stripAsserts (l : List Stmt) : List Stmt := l.filter (!isAssert ·)

def nodeCount : List Stmt → Nat
  | [] => 0
  | s :: r => s.width + nodeCount r

/-- The statements before the first assumption, its subject, and the statements after it. -/
def atAssert : List Stmt → Option (List Stmt × Atom × List Stmt)
  | [] => none
  | .assert a :: r => some ([], a, r)
  | s :: r => (atAssert r).map fun x => (s :: x.1, x.2)

/-- The condition of the branch, if `A` and `B` are its two outcomes and assume nothing else. -/
def branchOf (A B : Fn) : Option Atom :=
  match atAssert A.body, atAssert B.body with
  | some (pa, a, ra), some (pb, b, rb) =>
    if pb = pa ++ [.op .eqz a (.c 0) (.c 0)] ∧ b = .n (A.nIn + nodeCount pa) ∧ a.lt (A.nIn + nodeCount pa) = true ∧
        ra.all (!isAssert ·) = true ∧ rb.all (!isAssert ·) = true then some a else none
  | _, _ => none

/-- `A` without its assumption; the condition is its first result. -/
def thenFn (A : Fn) (a : Atom) : Fn := ⟨A.nIn, stripAsserts A.body, a :: A.outs⟩
def elseFn (B : Fn) : Fn := ⟨B.nIn, stripAsserts B.body, B.outs⟩

def muxes (c t e : Nat) : Nat → List Stmt
  | 0 => []
  | k + 1 => .op .mux (.n c) (.n t) (.n e) :: muxes c (t + 1) (e + 1) k

def nodesFrom (i k : Nat) : List Atom := (List.range k).map fun j => .n (i + j)

/-- Calls functions `t` (`thenFn`) and `e` (`elseFn`) on the `n` inputs and selects among their `k` results. -/
def joinFn (n k t e : Nat) : Fn :=
  ⟨n, .app t (nodesFrom 0 n) (k + 1) :: .app e (nodesFrom 0 n) k :: muxes n (n + 1) (n + k + 1) k,
    nodesFrom (n + 2 * k + 1) k⟩

def joinOk (ca cb c : Contract) (A B T E M : Fn) (t e : Nat) : Bool :=
  match branchOf A B with
  | none => false
  | some a =>
    decide (T = thenFn A a) && decide (E = elseFn B) && decide (M = joinFn A.nIn A.outs.length t e) &&
    decide (B.nIn = A.nIn) && decide (B.outs.length = A.outs.length) &&
    wfBody A.nIn A.body && wfBody B.nIn B.body &&
    decide (c = { ca with post := c.post }) && decide (c = { cb with post := c.post }) &&
    ca.coarser c.post && cb.coarser c.post && decide (c.pub = List.range A.nIn)

end Isa.Sym
