import Standards.Fips204.Fast
import FlatLedger.SignatureRows
import SlhCircuit.StandardForm
import Validator.ValidatorParts.Slh
import LedgerRules.LaneSigner
/-! Answers requests of code/shared/standard-vectors/run.py, one a line. The argument names the definitions that answer. -/
def unhex (s : String) : List Nat :=
  let a := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (a.size / 2)).map fun i => 16 * a[2 * i]! + a[2 * i + 1]!
def hex (b : List UInt8) : String := String.join (b.map fun x => String.ofList [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar])
def verdict (b : Bool) : String := if b then "1" else "0"

open Standards Standards.Fips204 in
def mldsa (set form : String) (pk m ctx s : List Nat) : Bool :=
  let bytes := fun (l : List Nat) => l.map (BitVec.ofNat 8)
  let _ := if set = "65" then ML_DSA_65 else ML_DSA_87
  LengthChecked (fun pk σ =>
    if form = "pure" then ML_DSA.Verify pk (bitsOfBytesLsb (bytes m)) σ (bytes ctx)
    else ML_DSA.Verify_μ pk (.ofFn fun i => .ofNat 8 (m.getD i 0)) σ) (bytes pk) (bytes s) == some true

open SlhRows in
def circuit (form : String) (pk m ctx s : List Nat) : Bool :=
  let bits := fun (l : List Nat) => l.flatMap (nb 8)
  if form = "pure" then verify (bits m) (bits s) (bits ctx) (bits pk)
  else Fast.inner (bits m) (Fast.chunks 1068 (bits s)) (bits pk)

open FlatLedger.Gate in
def flat (set : String) (pk m s : List Nat) : Bool :=
  let word := fun (a : Array Nat) j (i : Fin 128) => bits (a.getD (16 * j + i.val / 8) 0) (7 - i.val % 8)
  let run := fun (S : Slh (Fin 128 → F) Unit) =>
    @decide (S.Verify (word pk.toArray 0) (word pk.toArray 1) () (word s.toArray)) (instDecidableEqBool _ _)
  let m := m.map (BitVec.ofNat 8)
  if set = "SHAKE-128f" then run (slhShake word128 fun _ => m)
  else if h : 64 + 16 + m.length < 2 ^ 61 then run (ShaRows.slhSha word128 (fun _ => m) fun _ => h) else false

def validator (pk m ctx s : List Nat) : Bool :=
  let str := fun (l : List Nat) => l.map (Fin.ofNat 256)
  ByteValidator.RefusalTests.slh (str pk) (str ctx) (str m) (str s)

open LedgerRules.ChainCircuits.TransparentLane.StatelessSigner in
def lane (op : String) (f : List (List UInt8)) : String :=
  match op, f with
  | "slh-keygen", [seeds] => hex (keygen (seeds.take 16) (seeds.drop 32))
  | "slh-sign", [sk, _, m, ctx, rnd] => hex (sign (sk.take 16) ((sk.drop 16).take 16) (sk.drop 32) ctx m rnd)
  | _, [pk, _, m, ctx, s] => verdict (verify pk ctx m s)
  | _, _ => "?"

def main (args : List String) : IO Unit := do
  for line in (← (← IO.getStdin).lines) do
    let op :: set :: fields := line.splitOn " " | continue
    IO.println <| match args, fields.getD 1 "", fields.map unhex with
      | ["mldsa"], form, [pk, _, m, ctx, s] => verdict (mldsa set form pk m ctx s)
      | ["circuit"], form, [pk, _, m, ctx, s] => verdict (circuit form pk m ctx s)
      | ["flat"], _, [pk, _, m, _, s] => verdict (flat set pk m s)
      | ["validator"], _, [pk, _, m, ctx, s] => verdict (validator pk m ctx s)
      | ["lane"], _, f => lane op (List.map (List.map UInt8.ofNat) f)
      | _, _, _ => "?"
