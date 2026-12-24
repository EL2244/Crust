import RecursiveGate.RootCheck
import RecursiveGate.HashedVerifiers
/-! WideProof DIR: runs the verifier for wide shapes on one proof. DIR holds the block file k, the circuit c, the shape's words e, the words m (id, rank, key, digest) and the proof p. -/
open CompiledCircuits TowerField RecursiveGate RecursiveGate.RootCheck
def main (args : List String) : IO UInt32 := do
  let rd := fun (x : String) => IO.FS.readBinFile s!"{args.head!}/{x}"
  let w := fun (x : ByteArray) => wrd x.toList
  let e := (w (← rd "e")).map (·.toNat); let m := (w (← rd "m")).toList; let l := lqOf e
  let y := wide (← rd "k") (prepW (dg m 2) (m.getD 1 0).toNat (spOf e) (l.headD ⟨0, 0, 0, 0, 0⟩) l.tail) e[0]!
  let r := verify (xof realC) (← rd "c") y m (w (← rd "p"))
  IO.println s!"verify {r}"
  pure (if r then 0 else 1)
