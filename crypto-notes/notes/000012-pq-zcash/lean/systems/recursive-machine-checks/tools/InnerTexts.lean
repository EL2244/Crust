import tools.ToProg
import LedgerRules.HiddenChildArithmetic
import ServiceChild.ChildArithmetic
import LedgerRules.QuadSlotBytes
import RecursiveGate.FastCompression
/-! A test of the inner proofs' prover. InnerColumns h|s N DIR reads the files DIR/0 .. DIR/N-1, which list (column, value) as pairs of words,
    and evaluates on them the verifier texts of the history proof (h) or the service proof (s): the whole text, its arithmetic and the rows of its calls.
    It prints the start string, the record of a toy chain, and for each file whether everything vanishes. -/
namespace Tools
open CompiledCircuits TowerField LedgerRules.ChainCircuits
def vanish (p : Prog) (w : Nat → K) : Bool := let ρ : Env := ⟨w, realC, fun _ _ => []⟩
  let r := p.ops.foldl (fun (r : Array (List K)) o => r.push (match o with
    | .app o a => sem ρ o (a.map fun i => r[i]!.getD 0 0)
    | .out j i => [r[i]!.getD j 0])) #[]
  p.zs.all fun i => r[i]!.getD 0 0 = 0
def hold (l : List Rq) (w : Nat → K) : Bool := l.all fun q => q.1.foldl (fun s p => s ^^^ kmul (ev w p.1) (ev w p.2)) (ev w q.2) = 0
def record : W4 := let k : W4 := ⟨11, 12, 13, 14⟩
  chQuad (opsQuad 1 k k) false (fun e => (List.range (e ^ 3)).map fun i => ⟨e.toUInt64, i.toUInt64, 0, (e + 1).toUInt64 * (i + 1).toUInt64 * 0x9e3779b97f4a7c15⟩) 6
end Tools
open CompiledCircuits Tools in
def Tools.innerColumns (a : List String) : IO Unit := do
  let k := [11, 12, 13, 14]
  let (fd, p, q, r) := if a[0]! = "h" then let S := HiddenChild.pinned k; let t := HiddenChild.text S
      (t.fd, toProg (HiddenChild.stm S) [], toProg (HiddenChild.pureS S) [], (MaskedVerifierText.walk t t.sp [] []).1)
    else let S := ServiceTables.pinned k; let t := ServiceTables.text S
      (t.fd, toProg (ServiceTables.stm S) [], toProg (ServiceTables.pureS S) [], (IndexedVerifierText.walk t t.sp [] []).1)
  IO.println s!"FD {fd.map (·.toNat)}\nrecord {[record.a, record.b, record.c, record.d]}"
  for n in [0:a[1]!.toNat!] do
    let b ← IO.FS.readBinFile s!"{a[2]!}/{n}"
    let m : Std.HashMap Nat TowerField.K := (List.range (b.size / 16)).foldl (fun m i => m.insert (wd b (2 * i)) (.ofNat 64 (wd b (2 * i + 1)))) {}
    let w := fun c => m.getD c 0; let x := vanish p w; let y := vanish q w && hold r w
    IO.println s!"{n} {if x = y then toString x else "the two forms differ"}"
