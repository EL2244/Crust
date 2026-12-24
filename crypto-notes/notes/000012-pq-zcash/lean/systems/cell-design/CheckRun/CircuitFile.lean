import LeafSpec.MatrixBuilder
import Std.Data.HashMap
/-! Reads the circuit files that the prototypes export (`prover/src/export.rs`), for the compiled runs of the checkers. -/
namespace CircuitFile
open TowerField RowChecker

structure File where
  (o zb cap : Nat)
  params : Array Nat
  g : Glue
  (order fresh marks : Array Nat)

abbrev Rd := ReaderT ByteArray (StateM Nat)
def word : Rd UInt64 := do
  let b ← read; let i ← modifyGet fun i => (i, i + 8)
  pure ((List.range 8).foldr (fun j s => s <<< 8 ||| (b.get! (i + j)).toUInt64) 0)
def nat : Rd Nat := UInt64.toNat <$> word
def counted (f : Rd α) : Rd (Array α) := do
  let n ← nat; let mut a := Array.mkEmpty n
  for _ in [0:n] do a := a.push (← f)
  pure a
def lc : Rd Lc := Array.toList <$> counted do
  let c ← nat; let x ← word; let y ← word; let z ← word; pure (c, ⟨x.toBitVec, y.toBitVec, z.toBitVec⟩)
def dotRow : Rd (List (Lc × Lc) × Lc) := do
  let mut ps := #[]
  for _ in [0:8] do let a ← lc; let b ← lc; ps := ps.push (a, b)
  pure (ps.toList, ← lc)
def file : Rd File := do
  let o ← nat; let zb ← nat; let cap ← nat; let params ← counted nat
  let mul ← counted do let a ← lc; let b ← lc; let c ← lc; pure (a, b, c)
  let lin ← counted lc; let dot ← counted dotRow; let order ← counted nat; let fresh ← counted nat; let marks ← counted nat
  pure ⟨o, zb, cap, params, ⟨mul.toList, lin.toList, dot.toList⟩, order, fresh, marks⟩
def load (f : Rd α) (path : String) : IO α := do
  let b ← IO.FS.readBinFile path
  let (a, n) := (f.run b).run 0
  if n ≠ b.size then throw (.userError s!"{path}: bad length")
  pure a

def File.rows (f : File) : Nat := f.g.mul.length + f.g.lin.length + f.g.dot.length

def hashLc (l : Lc) (s : UInt64) : UInt64 :=
  l.foldl (fun s e => mixHash (mixHash s (hash e.1)) (mixHash (.ofBitVec e.2.c0) (mixHash (.ofBitVec e.2.c1) (.ofBitVec e.2.c2)))) s
instance : Hashable Row := ⟨fun r => r.ps.foldl (fun s p => hashLc p.2 (hashLc p.1 (s + 1))) (hashLc r.c 7)⟩
def index (R : Array Row) : Std.HashMap Row Nat := R.zipIdx.foldl (fun m (r, i) => m.insertIfNew r i) (.emptyWithCapacity R.size)
/-- the lookup that the checkers take as advice; the value of a missing row is past the table -/
def finder (m : Std.HashMap Row Nat) (r : Row) : Nat := m.getD r (2 ^ 40)
/-- distinct nonempty rows of the table, and how many of them the checker looked up -/
def coverage (R : Array Row) (find : Row → Nat) (used : Array Bool) : String :=
  let own := R.zipIdx.filter fun (r, i) => find r = i && r ≠ ⟨[], []⟩
  s!"reads {(own.filter fun (_, i) => used.getD i false).size} of {own.size} distinct rows over the word field"

def stem (path : String) : String := (path.splitOn "/").getLast!
def report (path : String) (r : Except String String) : IO Unit := match r with
  | .ok s => IO.println s!"{stem path}: accepted, {s}"
  | .error e => IO.println s!"{stem path}: refused, {e}"
end CircuitFile
