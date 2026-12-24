import tools.Setting
import RecursiveGate.HashedVerifiers
import RecursiveGate.RegistryGate
/-! CheckObjects DIR FILE..: Lean's own verifier and decider on objects (id, rank, output, accumulator, proof), under the files k, key and c.ID in DIR. With "flip N" before the files, it also flips one bit in every N-th word. -/
open CompiledCircuits DerivationTables LedgerRules.BackendDecider RecursiveGate
def objects [S : Shp] (dir : String) (step : Nat) (names : List String) : IO Unit := do
  let rd := fun (x : String) => IO.FS.readBinFile s!"{dir}/{x}"
  let fs ← ids.mapM fun i => do pure (i, ← rd s!"c.{i}")
  let b := fun i => (fs.lookup i).getD .empty; let k ← rd "k"; let key := of4 (words (← rd "key")); let R := reg b; let ky := LedgerRules.ChainCircuits.encW key
  IO.println s!"registry key {keyOk k b key}"
  for n in names do
    let w := RootCheck.wrd (← IO.FS.readBinFile n).toList; let i := w[0]!.toNat; let r := w[1]!.toNat; let h := xof cF; let s := RootCheck.rowOf R i
    let a := RootCheck.hw R i - 4; let y := RootCheck.vrA key k R i r; let nb := dimB R s.ib
    let pf := fun (w : Array TowerField.K) => RootCheck.verify h (b i) y (RootCheck.stm ky i r (h FrameRows.kA (w[0]! :: w[1]! :: ky.l ++ (w.extract 2 a).toList) 0).1) (w.extract a)
    IO.println s!"{(n.splitOn "/").getLast!} proof {pf w}, accumulator {decF k (files R) (nb + 2) nb s.ib (RecursiveVerifier.NodeText.f3 (w.extract 6 a).toList (RootCheck.np nb s.ib + 1))}"
    if 0 < step then
      let l := (Array.range ((w.size - 2) / step)).map (2 + step * ·)
      IO.println s!"  {l.size} flips, {((par (fun j => pf (w.modify j (· ^^^ .twoPow 64 (j * 37 % 64)))) l).filter (!·)).size} refused"
def main (a : List String) : IO Unit := do
  let (_, S) ← Tools.setting a.head!
  match a.tail with
  | "flip" :: n :: l => objects (S := S) a.head! n.toNat! l
  | l => objects (S := S) a.head! 0 l
