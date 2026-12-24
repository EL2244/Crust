import CheckRun.Shapes
import CellSpec.CellSoundness
import CellSpec.FreshWordAlgebra
import CellSpec.AbsenceNode
import CircuitAlgebra.ProgramSoundness
/-! Runs the checkers on exported circuits. Arguments: files, each named for its kind (block, signature, cell, clearing, merge, node, stamp).
A cell is checked against the file `signature` in its folder. -/
open TowerField RowChecker Leaf CircuitFile

def keysOnly := par 0 0 0 0 #[]

/-- The rows of Block.Sat and of SatHi are the rows of the exported block, which has the latter or not. -/
def checkBlock (m : Array (Array Nat)) : Except String String := do
  let same (a : List Nat) (b : Array Nat) := a.mergeSort == b.toList.mergeSort
  let mut high := 0
  for (k, M, U) in [(0, Dump.A, UpperBlocks.A), (1, Dump.B, UpperBlocks.B), (2, Dump.C, UpperBlocks.C)] do
    for j in [0:256] do for i in [0:64] do
      let r := m[k * 16384 + i * 256 + j]!
      if same (Bits.row M j i) r then continue
      if 187 ≤ j && j < 191 && Bits.row M j i == [] && same (Bits.row U (j - 187) i) r then high := high + 1
      else throw s!"matrix {k}, word {j}, bit {i}"
  pure (if high = 0 then "equal to Dump" else "equal to Dump with UpperBlocks")

open PreimageSigRows in
def checkSignature (f : File) : Except String String := do
  let Γ := gadget f; let R := tab Γ; let m := index R; let find := finder m
  let fresh (n : Nat) := 2 ^ 25 + n
  let isBit n := let v := var (fresh n); find (mulR v v v) < R.size
  -- advice: the word that each nonce equals, and the first of the 144 index bits
  let nonces := (List.range' 4 34).map fun n => ((List.range Γ.nw).find? fun i => find ⟨[], var (256 * (lst n + 1) + 166) ++ var (fresh i)⟩ < R.size).getD 0
  let some B := (List.range Γ.nw).find? fun b => (List.range' b 144).all isBit | throw "no run of 144 bits"
  let s ← check keysOnly B Γ R ((nonces ++ List.range' B 144).map fresh).toArray find
  let A := sweep B Γ.rows (.replicate Γ.nw false)
  let inputs := (f.fresh.extract 8).filter (· % 256 < 180)
  pure s!"{s.nh - 1} hash calls, {coverage R find s.used}; alg_det fixes {(A.filter id).size} of the other {Γ.nw - inputs.size - 144} fresh words"

def checkCell (f sig : File) : Except String String := do
  let p := f.params; let R := tableK f.g; let m := index R; let find := finder m
  let (_, s) ← Cell.check (par p[0]! p[1]! p[2]! p[3]! (p.extract 4)) f.o f.zb f.cap R f.fresh find (gadget sig)
  pure s!"{s.nh - f.zb - 1} hash calls, {f.rows} constraints, {coverage R find s.used}"

def checkClearing (f : File) : Except String String := do
  let R := tableK f.g; let m := index R; let find := finder m
  let (_, s) ← ClearedLeafRows.checkX keysOnly f.o f.zb f.cap R f.fresh find f.params[0]! f.params[1]!
  pure s!"{s.nh - f.params[1]!} hash calls, {coverage R find s.used} in one slot"

/-- nb, rows, lanes, zk, ns, bin, nfin, dom, then the levels -/
def mergeShape (p : Array Nat) : Shape := ⟨p[0]!, p[1]!, p[2]!, p[3]! == 1, p[4]!, p[5]!, p[6]!, p[7]!,
  (chunks 4 (p.extract 8)).map fun l => ⟨l[0]!, l[1]!, l[2]!, l[3]!⟩⟩
def dims (p : Array Nat) (i : Nat) : Option Dims := if p[i]! = 0 then none else some ⟨p[i]!, p[i + 1]!, p[i + 2]!⟩
def checkProgram (f : File) (prog : List Instr) : Except String String :=
  let R := table f.g; let m := index R
  if check f.o f.zb f.cap R f.order (finder m) prog then pure s!"{prog.length} instructions, {f.rows} constraints" else
    let bad := prog.foldl (fun (σ, n) i => let σ := stepS f.o f.zb f.cap R f.order (finder m) σ i; (σ, if σ.ok then n + 1 else n)) (⟨#[], 0, true⟩, 0)
    throw s!"row missing at instruction {bad.2} of {prog.length}, of kind {(prog.getD bad.2 (.inp true)).ctorIdx}"
/-- id, k, child, two, own and child's dimensions, the two leaf keys, the child's shape -/
def checkNode (f : File) := let p := f.params
  checkProgram f (nodeProg ⟨p[0]!, p[1]!, p[2]!, p[3]! == 1, (dims p 4).getD ⟨0, 0, 0⟩, dims p 7, mergeShape (p.extract 18), p.extract 10 14, p.extract 14 18⟩)
/-- id, k, band of levels, own and child's dimensions, the keys agg and sn, the children with their bands, their shape -/
def checkStamp (f : File) := let p := f.params; let n := p[18]!
  checkProgram f (stampProg ⟨p[0]!, p[1]!, p[2]!, p[3]!, (dims p 4).getD ⟨0, 0, 0⟩, dims p 7, mergeShape (p.extract (19 + 3 * n)),
    (chunks 3 (p.extract 19 (19 + 3 * n))).map fun c => (c[0]!, c[1]!, c[2]!), p.extract 10 14, p.extract 14 18⟩)

def main (args : List String) : IO Unit := args.forM fun path => do
  let kind (s : String) := (stem path).startsWith s
  if kind "block" then
    report path (checkBlock (← load ((Array.range (3 * 16384)).mapM fun _ => counted nat) path))
  else
    let f ← load file path
    report path <| ← if kind "signature" then pure (checkSignature f)
      else if kind "cell" then checkCell f <$> load file ((path.dropEnd (stem path).length).toString ++ "signature")
      else if kind "clearing" then pure (checkClearing f)
      else if kind "merge" then pure (mergeFile (Recursion.standardG keysOnly f.params[6]!) false f)
      else if kind "node" then pure (checkNode f)
      else pure (checkStamp f)
