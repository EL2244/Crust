import CheckRun.Gadget
import KernelRun.Copies
/-! Compares circuits stored as Lean data with the files of the same names in a folder, as the reader of the compiled runs reads them.
Where the folder has NAME.full, the whole export, the stored rows must be among its rows, and each listed copy must have all rows of the signature check in NAME.check. -/
open TowerField RowChecker Leaf CircuitFile KernelRun
def agrees (f : File) (sizes params marks : List Nat) (order : Option (List Nat)) (g : Glue) (fresh : Array Nat) : Bool :=
  [f.o, f.zb, f.cap] = sizes && f.params.toList.take 200 = params && f.marks.toList = marks && order.all (· = f.order.toList) && raw f.g = raw g && f.g.mul = g.mul && f.g.lin = g.lin && f.fresh = fresh
def chunks (l : List Nat) : List (List Nat) := (List.range (l.length / 11)).map fun k => (l.drop (11 * k)).take 11
def within (n : String) (f full check : File) : Bool := let Γ := gadget check
  if n = "Signature" then let m := index Γ.rows.toArray; f.order.toList = [Γ.nh, Γ.na, Γ.nw] && (raw f.g).all m.contains else
  let a : Circuit := ⟨⟨f.o, f.zb, f.cap, f.g, f.fresh, fun _ => 0, fun _ => (0, 0, 0), 0, 0, 0⟩, chunks (f.order.toList.drop 3), Γ⟩
  let m := index (raw full.g).toArray; let t := index (tableK full.g)
  [f.o, f.zb, f.cap] = [full.o, full.zb, full.cap] && f.params = full.params && f.fresh = full.fresh.take f.fresh.size && f.order.toList.take 3 = [Γ.nh, Γ.na, Γ.nw] &&
    (raw f.g).all m.contains && a.keys.all fun key => Γ.rows.all fun r => t.contains (normR (Cell.ren (a.column key) r))
open Lean in
macro "stored% " n:ident o:term : term => let f := fun x => mkIdent (`KernelRun ++ n.getId ++ x)
  `(($(quote n.getId.toString), fun f => agrees f [$(f `one), $(f `first), $(f `blocks)] $(f `params) $(f `marks) $o $(f `rows) $(f `fresh)))
def compareAll (dir : String) (l : List (String × (File → Bool))) : IO UInt32 := do
  let mut ok := true
  for (n, test) in l do
    let path := s!"{dir}/{n}"; let f ← load file path
    let r := test f && (← if ← System.FilePath.pathExists s!"{path}.full" then do pure (within n f (← load file s!"{path}.full") (← load file s!"{path}.check")) else pure true)
    IO.println s!"{n}: {if r then "same" else "differs"}"; ok := ok && r
  return if ok then 0 else 1
