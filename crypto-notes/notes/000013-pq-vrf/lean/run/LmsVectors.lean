import Vrf.Hash.Lms.Statement.Scheme
import Lean.Data.Json
/-! # Runs the VRF inside LMS on SHA-256

The argument is the file that lms-vectors.sh writes. The definitions of Vrf/Hash/Lms/Statement send each string that they hash to
Python's SHA-256, and their results are compared with the keys, signatures and outputs in the file. -/
namespace Vrf.Hash.Lms.Run
open Common (Bytes)
open Lean (Json)

def hex (b : Bytes) : String := String.ofList (b.flatMap fun x => [(x.val / 16).digitChar, (x.val % 16).digitChar])
def unhex (s : String) : Bytes :=
  let d := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (d.size / 2)).map fun i => Fin.ofNat 256 (16 * d[2 * i]! + d[2 * i + 1]!)
def fit (n : ℕ) (b : Bytes) : IO (Str n) := let a := b.toArray; pure fun i => a[i.1]!
def nodes (b : Bytes) : IO (List Node) := (List.range (b.length / 32)).mapM fun i => fit 32 (b.drop (32 * i))
def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD "null"
def check (name mine given : String) : IO Unit := IO.println s!"{if mine = given then "agrees" else "DIFFERS"}  {name}"
def flat (l : List Node) : String := hex (l.flatMap List.ofFn)

def replay (sha : Bytes → IO Node) (s : Shape) (j : Json) : IO Unit := do
  let name := str j "name"; let H (p : Point s.p Bytes Bytes) := sha p.bytes
  let pk : Key ← fit 48 ((unhex (str j "pk")).drop 8); let msg := unhex (str j "msg"); let b := unhex (str j "sig")
  let q := (b.take 4).foldl (256 * · + ·.1) 0; let y := (← nodes ((b.drop 40).take (32 * s.p))).toArray
  let π : Proof s Bytes := (msg, ← fit 32 (b.drop 8), fun i => y[i.1]!, ← nodes (b.drop (44 + 32 * s.p)))
  let m := "input".toUTF8.toList.map fun c => Fin.ofNat 256 c.toNat
  check s!"{name}: size" (toString (size s π)) (toString b.length)
  let v ← verify s H pk q m π
  check s!"{name}: accepted, with the output of stock.py" (v.elim "null" fun y => flat [y]) (str j "output")
  check s!"{name}: refused on another message" (toString (← verify s H pk q m (msg ++ [0], π.2)).isSome) "false"
  check s!"{name}: refused in another slot" (toString (← verify s H pk (q ^^^ 1) m π).isSome) "false"
  let k : Private s := .inl (← fit 32 (unhex (str j "seed")))
  let d ← H (.digest pk.salt (ix q) π.2.1 msg)
  check s!"{name}: chain values and output from the seed" (flat ((← eval s H k pk q m) :: .ofFn (← values s H k pk.salt q (s.digits d))))
    (flat (v.toList ++ y.toList))
end Vrf.Hash.Lms.Run
open Vrf.Hash.Lms Run in
def main (args : List String) : IO Unit := do
  let cases ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile args.head!) >>= (·.getArr?))
  let code := "import sys, hashlib\nfor l in sys.stdin: print(hashlib.sha256(bytes.fromhex(l)).hexdigest(), flush=True)"
  let py ← IO.Process.spawn { cmd := "python3", args := #["-c", code], stdin := .piped, stdout := .piped }
  let sha (b : Common.Bytes) := do py.stdin.putStrLn (hex b); py.stdin.flush; fit 32 (unhex (← py.stdout.getLine))
  for c in cases do replay sha (stock 20 (by decide)) c
