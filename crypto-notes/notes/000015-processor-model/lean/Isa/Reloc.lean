import Isa.Contract
import Isa.Sym.Trie
/-!
# A program as a part of a larger one

A contract of a small program `p` also holds in a program `P` that contains the instructions and data of `p` under
other numbers.  The proofs are in `RelocSound.lean`.
-/
namespace Isa
open Core X86 Sym

deriving instance DecidableEq for E
deriving instance DecidableEq for Access
deriving instance DecidableEq for Next
deriving instance DecidableEq for Micro

/-- Numbers from `s` on go to numbers from `t` on; the first pair `(s, t)` with `s ≤ i` counts. -/
def shiftBy : List (Nat × Nat) → Nat → Nat
  | [], i => i
  | (s, t) :: r, i => if s ≤ i then i - s + t else shiftBy r i

structure Reloc where
  code : List (Nat × Nat)    -- instructions of `p` to instructions of `P`
  back : List (Nat × Nat)    -- and back
  data : List Nat            -- the numbers in `P` of the data blocks of `p`
  ends : List Nat            -- instructions of `p` that are followed by another one in `P`
  nData : Nat                -- the number of data blocks of `P`
  deriving DecidableEq, Repr, Inhabited

namespace Reloc

def base (L : Reloc) (b : Nat) : Nat := if b < L.data.length then L.data.getD b 0 else b - L.data.length + L.nData

def sym (L : Reloc) : Sym → Sym
  | .code i => .code (shiftBy L.code i)
  | .data j => .data (L.base j)

def unsym (L : Reloc) : Sym → Sym
  | .code i => .code (shiftBy L.back i)
  | .data j => .data (L.data.idxOf j)

def unop (L : Reloc) : Operand → Operand
  | .mem m => .mem { m with sym := m.sym.map L.unsym }
  | .label s => .label (L.unsym s)
  | o => o

def uninstr (L : Reloc) (i : Instr) : Instr := { i with ops := i.ops.map L.unop }

def expr (L : Reloc) : E → E
  | .src s => .src s
  | .sym s => .sym (L.sym s)
  | .next => .next
  | .op o a b c => .op o (expr L a) (expr L b) (expr L c)
  | .sel x alts => .sel (expr L x) alts

def access (L : Reloc) (x : Access) : Access := { x with addr := L.expr x.addr, store := x.store.map L.expr }

def next (L : Reloc) : Next → Next
  | .fall => .fall
  | .jump t => .jump (L.expr t)
  | .branch c t => .branch (L.expr c) (L.expr t)

def micro (L : Reloc) (μ : Micro) : Micro :=
  { μ with acc := μ.acc.map L.access, sets := μ.sets.map fun p => (p.1, L.expr p.2), leaks := μ.leaks.map L.expr,
           require := μ.require.map L.expr, next := L.next μ.next }

def region (L : Reloc) (r : Region) : Region := { r with base := L.base r.base }

def place (L : Reloc) : Place → Place
  | .reg l => .reg l
  | .cell b k => .cell (L.base b) k

def val (L : Reloc) : Val → Val
  | .ptr b o => .ptr (L.base b) o
  | .code i => .code (shiftBy L.code i)
  | v => v

def entry (L : Reloc) (e : Place × Val) : Place × Val := (L.place e.1, L.val e.2)

/-- The contract in the numbers of the larger program. -/
def contract (L : Reloc) (c : Contract) : Contract :=
  ⟨shiftBy L.code c.entry, c.regions.map L.region, c.aligns.map fun a => (L.base a.1, a.2), c.pre.map L.entry,
    c.post.map L.entry, L.val c.exit, c.pub⟩

end Reloc

def noNextE : E → Bool
  | .src _ | .sym _ => true
  | .next => false
  | .op _ a b c => noNextE a && noNextE b && noNextE c
  | .sel x _ => noNextE x

/-- The instruction does not use the address of the following one. -/
def noNext (μ : Micro) : Bool :=
  (match μ.acc with | some x => noNextE x.addr && x.store.all noNextE | none => true) &&
  μ.sets.all (noNextE ·.2) && μ.leaks.all noNextE && μ.require.all noNextE &&
  (match μ.next with | .jump t => noNextE t | _ => false)

/-- The code from `a` on is not the code from `b` on. -/
def differ (T : Trie Instr) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    match T.get a, T.get b with
    | some x, some y => decide (x ≠ y) || differ T n (a + 1) (b + 1)
    | _, _ => false

def Reloc.instrOk (L : Reloc) (T : Trie Instr) (i : Nat) (ins : Instr) : Bool :=
  match T.get (shiftBy L.code i) with
  | none => false
  | some big =>
    decide (L.uninstr big = ins) &&
    (match sem ins with
     | none => true
     | some μ => decide (sem big = some (L.micro μ)) && (!L.ends.contains i || noNext μ)) &&
    (L.ends.contains i || shiftBy L.code (i + 1) == shiftBy L.code i + 1) &&
    L.ends.all fun e => e == i || differ T 4096 (shiftBy L.code e) (shiftBy L.code i)

def Reloc.codeOk (L : Reloc) (T : Trie Instr) : Nat → List Instr → Bool
  | _, [] => true
  | i, ins :: r => L.instrOk T i ins && L.codeOk T (i + 1) r

/-- `P` contains `p` at the numbers given by `L`. -/
def Reloc.ok (L : Reloc) (p P : Program) : Bool :=
  L.nData == P.data.length && decide (L.data.map (P.data[·]?) = p.data.map some) && decide L.data.Nodup &&
    L.codeOk (Trie.ofList P.code) 0 p.code

end Isa
