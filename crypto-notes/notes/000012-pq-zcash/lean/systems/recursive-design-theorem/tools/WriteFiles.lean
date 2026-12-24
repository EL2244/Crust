import tools.Checks
import Validator.Validator
/-! The validator's input from the prover's folder DIR (see recursive-machine-checks/tools): the 234 files that the circuit digest hashes, and the advice.
Nothing here is trusted, since the validator tests both. -/
open CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.BackendDecider RecursiveGate Tools
namespace ValidatorTools
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
attribute [local instance] ReadStatement.shpR
/-- An op list with its layout, as lists. -/
structure Part where
  p : Prog
  vars : Array (Nat × Kv)
  blk : Array Nat
  fresh : Array ((Nat × Nat) × Kv)
def part : Rd Part := do
  let p ← prog; let v ← many do pure (← word, ← form)
  let b ← many do pure (← word, ← word)
  let f ← many do pure ((← word, ← word), ← form)
  pure ⟨p, v, b.foldl (fun a x => a.setIfInBounds x.1 x.2) (.replicate p.ops.size 0), f⟩
/-- A repeated part in copy j: blocks from first on move by j. -/
def Part.copy (x : Part) (first j : Nat) : Part := let c := fun y => if y / 256 < first then y else y + 256 * j; let f := fun (v : Kv) => v.map fun e => (c e.1, e.2)
  ⟨{ x.p with port := x.p.port.map fun y => (y.1, c y.2) }, x.vars.map fun y => (y.1, f y.2), x.blk.map (· + j), x.fresh.map fun y => (y.1, f y.2)⟩
def putKv (b : ByteArray) (v : Kv) : ByteArray := v.foldl (fun b e => puts b [e.1, e.2.toNat]) (put b v.length)
def putOp (b : ByteArray) : Op → ByteArray
  | .out j r => puts b [20, j, 1, r]
  | .app o a => let c := code o
    let t := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 13, 14, 15, 16, 17, 18].getD c.head! 0; putL (puts b [t, c.getD 1 0 + 256 * c.getD 2 0 + 65536 * c.getD 3 0]) a
def Part.put (b : ByteArray) (x : Part) : ByteArray :=
  let b := putL (putL (x.p.ops.foldl putOp (Tools.put b x.p.ops.size)) x.p.zs) x.p.pub
  let b := x.p.port.foldl (fun b y => puts b [y.1, y.2]) (Tools.put b x.p.port.length)
  let b := putL (x.vars.foldl (fun b y => putKv (Tools.put b y.1) y.2) (Tools.put b x.vars.size)) x.blk.toList
  x.fresh.foldl (fun b y => putKv (Tools.put b (64 * y.1.1 + y.1.2)) y.2) (Tools.put b x.fresh.size)
def pairs (b : ByteArray) (l : Array (Nat × Nat)) : ByteArray := l.foldl (fun b y => puts b [y.1, y.2]) (put b l.size)
/-- The numbered parts of the advice for circuit i. -/
def advice (dir : String) (i : Nat) : IO (List (Nat × ByteArray)) := do
  let rd : Rd _ := do
    let first ← word; let _ ← word
    let l ← many do pure (String.ofList ((← many word).toList.map Char.ofNat), ← part)
    pure (first, l.toList, ← many do pure (← word, ← word), ← many do pure (← word, ← word))
  let (first, l, mb, mw) := ((rd.run (← IO.FS.readBinFile s!"{dir}/a.{i}")).run 0).1
  let t := readTrace (DerivationTables.wide i) (← IO.FS.readBinFile s!"{dir}/t.{i}"); let (p, L) := frameAd t (frameStm (ReadStatement.dial ReadStatement.c0) i)
  let k := (kids i).length; let get := fun s => (l.lookup s).toList
  let named := [(1, "app"), (2, "row0"), (3, "sig0"), (4, "row1"), (5, "sig1"), (9, "glue"), (10, "open"), (11, "file"), (16, "join"), (17 + k, "end")]
  let parts : List (Nat × Part) := (0, ⟨p, t.vars.toArray, (Array.range p.ops.size).map L.blk, #[]⟩) :: named.flatMap (fun x => (get x.2).map (x.1, ·)) ++
    (List.range k).flatMap fun j => (get "kid").map (17 + j, ·.copy first j) ++ (get "slots").map (18 + k + j, ·.copy first j)
  let inner := if get "whole" matches [] then [] else [(6, pairs (pairs ((["file", "whole", "pure"].flatMap get).foldl Part.put .empty) mb) mw)]
  -- for wide files: the blocks with a second output half, and the columns whose constraints the parts need
  let cols := parts.flatMap fun x => (x.2.vars.toList.map (·.2) ++ x.2.fresh.toList.map (·.2)).flatten.map (·.1) ++ x.2.blk.toList.flatMap fun b => List.range' (256 * b + 166) 46
  let sets := if !DerivationTables.wide i then [] else
    [(7, putL .empty ((List.range (cap i)).filter t.xb)), (8, putL .empty ((Std.HashSet.ofList cols).erase 168).toList)]
  pure (parts.map (fun x => (x.1, Part.put .empty x.2)) ++ inner ++ sets)
/-- DIR OUT: writes OUT/f.0 to OUT/f.233 and OUT/advice. -/
def writeFiles (dir out : String) : IO Unit := do
  let k ← IO.FS.readBinFile s!"{dir}/k"; let b := byId .empty (← ids.mapM fun i => do pure (i, ← IO.FS.readBinFile s!"{dir}/c.{i}"))
  let fl := bytes (#[1] ++ ka) :: (LedgerRules.BackendDecider.wide k).toList ++ bytes (cst k) ::
    (reg b).toList.flatMap fun s => [nats [s.id, s.r0, s.r1, s.ch, s.ib], img k (wW k) s]
  for (x, j) in fl.zipIdx do IO.FS.writeBinFile s!"{out}/f.{j}" x
  let mut at_ := Array.replicate 8448 8448; let mut body := puts .empty (.replicate 32 0)
  for i in ids do for (j, x) in ← advice dir i do at_ := at_.set! (128 * i + j) (8448 + body.size / 8); body := body ++ x
  IO.FS.writeBinFile s!"{out}/advice" (puts .empty at_.toList ++ body)
  IO.println s!"{fl.length} files of {(fl.map (·.size)).sum} bytes, advice of {8 * 8448 + body.size} bytes"
end ValidatorTools
