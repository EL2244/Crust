import LedgerRules.GateAlgebra
import LedgerRules.RecursiveNode
import LedgerRules.VirtualLockStep
import SignedFloor.FloorRows
import Std.Data.HashMap
import Std.Data.HashSet
/-! tool (no theorem): distinct ops of V on the circuit's term algebra, C = 4, history rows apart -/
open LedgerRules.ChainCircuits CompiledCircuits
def opn : Opc → String × UInt64
  | .var i => ("var", hash i) | .bit i => ("bit", hash i) | .cst c => ("cst", hash c.toNat) | .xor => ("xor", 0) | .sc c => ("sc", hash c.toNat)
  | .gate => ("gate", 0) | .not => ("not", 0) | .call a b _ => ("call", hash (a, b)) | .node _ => ("call", 1) | .alu => ("alu", 0) | _ => ("other", 0)
unsafe def walk (t : Tm) : StateM (Std.HashMap USize UInt64 × Std.HashMap UInt64 String) UInt64 := do
  if let some h := (← get).1[ptrAddrUnsafe t]? then return h
  let h ← match t with
    | .nil => pure 1 | .cons a b => do pure (mixHash 2 (mixHash (← walk a) (← walk b))) | .out j a => do pure (mixHash 3 (mixHash (hash j) (← walk a)))
    | .app o a => do let h := mixHash (mixHash (hash (opn o).1) (opn o).2) (← walk a); modify fun s => (s.1, s.2.insert h (opn o).1); pure h
  modify fun s => (s.1.insert (ptrAddrUnsafe t) h, s.2); pure h
unsafe def cnt (d : Option Nat) (vt : Virt := .empty) : String := Id.run do
  let P : Par := { C := 4, vt }; let A := tmAlg fun t => ⟨.ofNat _ (t + 1), .ofNat _ (t + 2), .ofNat _ (3 * t + 5), .ofNat _ (7 * t + 9)⟩
  let w := vars.w; let n := vars.n; let b := vars.b; let s := vt.shape
  let pa (k l : Nat) := (List.range l).map fun i => (b (k + i), w (k + i))
  let pos := (List.range 4).map fun i => let k := 1000 * (i + 1)
    (⟨b k, b (k+1), b (k+2), n k, w k, w (k+1), w (k+2), w (k+3), w (k+4), pa (k+100) 57, ⟨(List.range s.1).map (w <| k+10+·), (List.range s.2.1).map (n <| k+10+·), (List.range s.2.2.1).map (b <| k+10+·), pa (k+300) s.2.2.2⟩⟩ : Pos _ _ _)
  let x : VPub _ _ _ := ⟨w 0, b 0, b 1, b 2, w 1, w 2, w 3, (List.range 4).map fun i => (b (10+i), w (10+i), w (20+i)), n 0, n 1, w 4, n 2⟩
  let v : VWit _ _ _ := ⟨n 3, w 30, w 31, w 32, w 33, w 34, w 35, w 36, b 3, b 4, n 4, pos, ⟨w 40, w 41, w 42, n 5, n 6, b 5⟩, w 43, n 7, n 8, []⟩
  let ts := (V A P (hGap P false 0) x v ++ d.toList.flatMap fun d => flr A x v ⟨w 50, w 51, b 50, pa 9000 d⟩).flatMap (zeros ·.2)
  let m := ((ts.mapM walk).run ({}, {})).2.2
  toString (["call", "alu", "gate", "sc", "xor", "not", "var", "bit"].map fun k => (k, (m.values.filter (· == k)).length))
#eval IO.println s!"without the floor {cnt none}\nwith the floor {cnt (some 32)}"
