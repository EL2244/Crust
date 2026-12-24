import Std.Data.HashMap
import LedgerSpec.SetNames
import ExecutableRuns.HashInstances
/-! Prover-side helpers: pure evaluation, siblings, paths. -/
namespace RunHarness
open PrimeDesign
variable (E : Env) (c : Cfg)
def ev {α : Type} [Inhabited α] (p : Pg α) : α := (p.run E).getD default
def must {α : Type} (s : String) (p : Pg α) : IO α := match p.run E with | some a => pure a | none => throw (IO.userError s!"FAIL {s}")
/-- siblings from the top down for leaf number i of tree t leaf s d l -/
def sibs {α : Type} (t : Tag) (leaf : List α → Pg W) (s : Nat) : Nat → List α → Nat → List W
  | 0, _, _ => []
  | d + 1, l, i => let a := l.take (s * 2 ^ d); let b := l.drop (s * 2 ^ d)
    if i.testBit d then ev E (tree t leaf s d a) :: sibs t leaf s d b i else ev E (tree t leaf s d b) :: sibs t leaf s d a i
def listPth (l : List W) (i : Nat) : Pth := let q := i / c.ch
  ⟨(l.drop (q * c.ch)).take c.ch, q, sibs E .nd (h .ch) c.ch (lg (l.length / c.ch)) l q, 0, []⟩
def olist (k : Kind) (l : List W) : Op := .list k (fill c l)
/-- a path to x through joins; bits and siblings from the top -/
def opPth (x : W) : Op → Option (Pth × List Bool)
  | .list _ l => (l.idxOf? x).map fun i => (listPth E c l i, [])
  | .join a b => match opPth x a with
    | some (p, bs) => some ({ p with up := ev E (b.name c) :: p.up }, false :: bs)
    | none => (opPth x b).map fun (p, bs) => ({ p with up := ev E (a.name c) :: p.up }, true :: bs)
  | _ => none
def pthOf (x : W) (o : Op) : Option Pth := (opPth E c x o).map fun (p, bs) => { p with j := bs.foldl (fun n b => 2 * n + b.toNat) 0 }
def le (n v : Nat) : Str := (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i % 256)
def compact (n : Nat) : Str := if n < 253 then le 1 n else if n < 65536 then 253 :: le 2 n else 254 :: le 4 n
/-- Collisions, zeros, slips on a log, by hashing on outputs. -/
def tally (l : List Ev) : Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut m : Std.HashMap Nat Call := {}; let mut coll := 0; let mut zr := 0; let mut slip := 0; let mut nc := 0; let mut ns := 0
  for e in l do
    match e with
    | .call u => let y := E.H u; nc := nc + 1
                 if y = 0 then zr := zr + 1
                 if m[y.toNat]?.getD u ≠ u then coll := coll + 1
                 m := m.insertIfNew y.toNat u
    | .same a b => ns := ns + 1; if sorted a ≠ sorted b then slip := slip + 1
    | _ => pure ()
  return (nc, m.size, ns, coll, zr, slip)
end RunHarness
