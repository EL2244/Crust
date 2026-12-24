import RecursiveGate.RegistryTestEnd
import tools.Setting
/-! DIR: Lean's validator as a program, with a miner for the transparent pool. It reads the circuit files c.ID, the block file k and the registry key in DIR,
    and then answers one line for each line of input. Bytes are written in hexadecimal. Each block is judged by `nodeX` with `sealOk`, the test that `rec_chainP` assumes.
    store X: keeps the string X for the evidence that is its digest.   check B S E: `RootCheck.Check` in pool (0) or block (1) form.
    deposit: drafts a section that spends the miner's ripe coins; answers digest, id and value.   exit V: drafts a section that pays V out; answers its digest.
    block X K, try X K: mines the stamps of the block X, with a coinbase that mints to K or, for "-", pays a coin; try does not keep the block.
    If BLOCKS names a file, each kept block is written there: header words, transparent part, shielded part. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.BackendDecider CompiledCircuits CompiledCircuits.Cfg RecursiveGate
namespace Tools.Validator
def c := testCfg
def o : Ops W4 := (c.instQ rfl c.chid QuadByteHash.p12).o
def N : Prim := primL 1 8192
def q : TransparentLane.Cf W4 Bytes := cfBr N 50000 [] fun _ => 1
def L : LaneB W4 := laneNet N o q
def unhex (s : String) : Bytes := let b := s.toUTF8; let d : UInt8 → UInt8 := fun x => if x ≥ 97 then x - 87 else x - 48
  (List.range (b.size / 2)).map fun i => (16 : UInt8) * d b[2 * i]! + d b[2 * i + 1]!
def word (s : String) : W4 := .ofNat (Codec.ofLE (unhex s))
def hw (x : W4) : String := hex x.bytes
def run (args : List String) : IO Unit := do
  let (_, S0) ← setting args[0]!; let P := c.P
  let fs ← DerivationTables.ids.mapM fun i => do pure (i, ← IO.FS.readBinFile s!"{args[0]!}/c.{i}")
  let S := DerivationTables.reg (S := S0) fun i => (fs.lookup i).getD .empty
  let k ← IO.FS.readBinFile s!"{args[0]!}/k"; let key : W4 := .ofNat (Codec.ofLE (← IO.FS.readBinFile s!"{args[0]!}/key").toList)
  let g := RootCheck.rgy key k S 65 11; let t := RootCheck.tab3 65 11 7 (RootCheck.vr key k S) g.rk
  let vf := RootCheck.vfS key k S (RecursiveGate.xof RecursiveGate.cF) (RootCheck.look3 t (RootCheck.vr key k S))
  let B : Branch W4 := { c.toBranch ⟨key.a.toBitVec, key.b.toBitVec, key.c.toBitVec, key.d.toBitVec⟩ ⟨.recSig, 16, false, false, []⟩ with cap := 4095, nst := 32 }
  let out ← IO.getStdout; let say := fun (s : String) => do out.putStrLn s; out.flush
  say s!"key {regKeyWide k S == ws4 key} record {RootCheck.rootB key k S 65 11 7} bytes {g.pool} {g.blk}"
  let file ← (← IO.getEnv "BLOCKS").mapM (IO.FS.Handle.mk · .write); let log := fun (l : List Bytes) => file.forM fun f => do f.putStrLn (" ".intercalate (l.map hex)); f.flush
  let a := pkOf N 5 0
  let mut s : St W4 (c.Hs.S W4) × L.S := (genesis o P c.Hs, L.init); let mut store : List (Bytes × Bytes) := []; let mut drafts : List (Sec Bytes) := []
  repeat
    let u : Lane.St Nat := s.2.1
    match ((← (← IO.getStdin).getLine).trimAscii.toString.splitOn " ") with
    | ["store", x] => let y := unhex x; store := ((bytes (hsh ⟨y.toArray⟩)).toList, y) :: store; say "ok"
    | ["check", b, x, e] => say s!"{RootCheck.checkT key k S 11 7 (RecursiveGate.xof RecursiveGate.cF) o g t (b == "1") (unhex x) (unhex e)}"
    | ["deposit"] => let x := draft N a 7 (coins N a 7 u) [] 0; drafts := x :: drafts; say s!"{hw (x.head q).1} {hw (.ofNat (x.head q).2)} {x.vin}"
    | ["exit", v] => let x := draft N a 7 [] [addr N a 7 u.ht v.toNat!] (u.ht + 40); drafts := x :: drafts; say s!"{hw (x.head q).1}"
    | [cmd, x, pay] =>
      let r : Option _ := do
        let (ws, _) ← (blkC P).parse (unhex x); let l ← ws.mapM fun w => (res s.1.ancs w.txs w.off).map (·, w.ev); let ks := l.map (·.1)
        let hs := (Blk.heads o P ks).map fun h => (h, (drafts.find? fun y => (y.head q).1 == h.dig).map fun y => (signSec N q 5 0 7 u.ht y h.txid h.vbal []).2)
        let (lb, ms) ← mine N o q s.2 s.1.n hs [] (if pay == "-" then addr N a 7 s.1.n else mint (word pay) s.1.n)
        let hd := header P o ((apply o P c.Hs s.1 ks (ms.map (mintCm o))).toOption.getD s.1) l ms
        let y ← nodeX o c.Hs B {} L (fun _ => true) (fun y => sealOk o P g vf (fun e => (store.lookup e).getD []) y.1 y.2) s (hd, L.word lb) lb (printBlk P l ms)
        pure (y.1, hd, ms, [hd.1.bytes ++ hd.2.bytes ++ (L.word lb).bytes, lb, printBlk P l ms])
      match r with
      | none => say "refused"
      | some (s', hd, ms, raw) =>
        if cmd == "block" then s := s'; log raw
        say (" ".intercalate ("taken" :: hw hd.1 :: hw hd.2 :: ms.flatMap fun m => [hw (.ofNat m.1), hw m.2.1, toString m.2.2]))
    | _ => break
end Tools.Validator
