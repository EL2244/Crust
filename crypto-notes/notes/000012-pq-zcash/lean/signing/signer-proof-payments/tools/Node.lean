import tools.Parts
/-! Node DIR: Lean's validator as a program, with a miner for the transparent pool. It speaks as tools/Validator.lean of systems/recursive-machine-checks does.
    Each block is judged by the step of `AcceptedUR`, with the verifier and the cut that `recU_chainO` names.
    check B X E: the first stamp of the block X in the pool, riding (0, by `rideU` with Ver) or merged (1, by `paidU`); E holds the object, the blinded keys and, for 0, the key proof. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.BackendDecider CompiledCircuits CompiledCircuits.Cfg RecursiveGate CompiledCircuits.BlakeRowVerifier
namespace Tools.Node
def c := testCfg
def o : Ops W4 := (c.instQ rfl c.chid QuadByteHash.p12).o
def N : Prim := primL 1 8192
def q : TransparentLane.Cf W4 Bytes := cfBr N 50000 [] fun _ => 1
def L : LaneB W4 := laneNet N o q
def unhex (s : String) : Bytes := let b := s.toUTF8; let d : UInt8 → UInt8 := fun x => if x ≥ 97 then x - 87 else x - 48
  (List.range (b.size / 2)).map fun i => (16 : UInt8) * d b[2 * i]! + d b[2 * i + 1]!
def word (s : String) : W4 := .ofNat (Codec.ofLE (unhex s))
def hw (x : W4) : String := hex x.bytes
/-- the record of the branch whose registry key is pin -/
def row (pin : TowerProofs.Rows.D) : Branch W4 := { c.toBranch pin ⟨.e, 16, false, false, []⟩ with cap := 4095, nst := 32 }
end Tools.Node
open Tools.Node in
def main (args : List String) : IO Unit := do
  let P := c.P; let fs ← PaymentCircuits.ids.mapM fun i => do pure (i, ← IO.FS.readBinFile s!"{args[0]!}/c.{i}")
  let S := PaymentCircuits.reg fun i => (fs.lookup i).getD .empty
  let k ← IO.FS.readBinFile s!"{args[0]!}/k"; let key : W4 := .ofNat (Codec.ofLE (← IO.FS.readBinFile s!"{args[0]!}/key").toList)
  let pin : TowerProofs.Rows.D := ⟨key.a.toBitVec, key.b.toBitVec, key.c.toBitVec, key.d.toBitVec⟩; let g := rgU pin
  let vf := RootCheck.vfS key k S (RecursiveGate.xof RecursiveGate.cF) (RootCheck.look3 (RootCheck.tab3 65 11 7 (RootCheck.vr key k S) g.rk) (RootCheck.vr key k S))
  let B := row pin
  let out ← IO.getStdout; let say := fun (s : String) => do out.putStrLn s; out.flush
  say s!"key {regKeyWide k S == ws4 key}"
  let a := pkOf N 5 0
  let mut s : St W4 (c.Hs.S W4) × L.S := (genesis o P c.Hs, L.init); let mut store : List (Bytes × Bytes) := []; let mut drafts : List (Sec Bytes) := []
  repeat
    let u : Lane.St Nat := s.2.1; let as := s.1.ancs
    let packs := fun (x : String) => ((blkC P).parse (unhex x)).bind fun y => y.1.mapM fun w => (res as w.txs w.off).map (·, w.ev)
    match ((← (← IO.getStdin).getLine).trimAscii.toString.splitOn " ") with
    | ["store", x] => let y := unhex x; store := ((bytes (hsh ⟨y.toArray⟩)).toList, y.drop 1) :: store; say "ok"
    | ["check", b, x, e] =>
      let p := (((packs x).getD []).headD default).1; let e := unhex e; let n := e.length - (if b == "0" then 11536 else 0); let y := cutU id p.length (e.take n); let bs := busOf o P p y.1
      say s!"{if b == "0" then bs.length == 1 && bs.all (rideU o cidH g (anc o p) y.2 (ver fR ((pinU cidH).at (fileU cidH 4)) · · ⟨(e.drop n).toArray⟩) vf) else paidU o cidH g false (anc o p) bs y.2 vf}"
    | ["deposit"] => let x := draft N a 7 (coins N a 7 u) [] 0; drafts := x :: drafts; say s!"{hw (x.head q).1} {hw (.ofNat (x.head q).2)} {x.vin}"
    | [cmd, x, pay] =>
      let r : Option _ := do
        let l ← packs x; let ks := l.map (·.1)
        let hs := (Blk.heads o P ks).map fun h => (h, (drafts.find? fun y => (y.head q).1 == h.dig).map fun y => (signSec N q 5 0 7 u.ht y h.txid h.vbal []).2)
        let (lb, ms) ← mine N o q s.2 s.1.n hs [] (if pay == "-" then addr N a 7 s.1.n else mint (word pay) s.1.n)
        let hd := header P o ((apply o P c.Hs s.1 ks (ms.map (mintCm o))).toOption.getD s.1) l ms; let x := printBlk P l ms
        let y ← (checkRow c.Hs B o {} L (fun st _ => ckU o P cidH (cutU fun e => (store.lookup e).getD []) g vf s.1.ancs x st) s (hd, L.word lb) lb x).toOption
        pure (y.1, hd, ms)
      match r with
      | none => say "refused"
      | some (s', hd, ms) =>
        if cmd == "block" then s := s'
        say (" ".intercalate ("taken" :: hw hd.1 :: hw hd.2 :: ms.flatMap fun m => [hw (.ofNat m.1), hw m.2.1, toString m.2.2]))
    | _ => break
