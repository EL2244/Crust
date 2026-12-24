import LedgerRules.LimbTerms
import Std.Data.HashMap
/-! Advice: the op list of a statement. Shared subterms are found by their addresses, so each is listed once. The checks do not trust the result. -/
namespace Tools
open CompiledCircuits
structure Ssa where
  ops : Array Op := #[]
  seen : Std.HashMap USize Nat := {}
/-- the entries of a tuple -/
partial def items : Tm → Array Tm → Array Tm
  | .cons h t, a => items t (a.push h)
  | _, a => a
unsafe def reg (t : Tm) : StateM Ssa Nat := do
  let p := ptrAddrUnsafe t
  if let some r := (← get).seen[p]? then return r
  let o ← match t with
    | .app o a => do let l ← (items a #[]).mapM reg; pure (Op.app o l.toList)
    | .out j u => do pure (Op.out j (← reg u))
    | _ => pure (Op.app (.cst 0) [])
  modifyGet fun s => (s.ops.size, ⟨s.ops.push o, s.seen.insert p s.ops.size⟩)
unsafe def toProgU (s : Stm) (pc : List Nat) : Prog :=
  let t := ShareCommon.shareCommon' s.tm; let y := (items t #[]).map (items · #[])
  let ((z, u, q), m) := (do pure (← y[0]!.mapM reg, ← y[1]!.mapM reg, ← y[2]!.mapM reg) : StateM Ssa _).run {}
  ⟨m.ops, z.toList, u.toList, q.toList.zip pc⟩
/-- pc = columns of the ports -/
@[implemented_by toProgU] opaque toProg (s : Stm) (pc : List Nat) : Prog := ⟨#[], [], [], []⟩
end Tools
