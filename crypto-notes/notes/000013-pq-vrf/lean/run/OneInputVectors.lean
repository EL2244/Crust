import Vrf.Hash.OneInput.Statement.Scheme
import Lean.Data.Json
import Std.Data.HashMap
/-! # Replays the one-input VRF of ref.py

The argument is the file that one-input-vectors.sh writes. It lists each input that ref.py gave to SHA-256, with the digest. The
definitions of Vrf/Hash/OneInput/Statement run on this table, and a run stops at the first input that ref.py did not hash. -/
namespace Vrf.Hash.OneInput.Run
open Common (Bytes)
open Lean (Json)

def hex (b : Bytes) : String := String.ofList (b.flatMap fun x => [(x.val / 16).digitChar, (x.val % 16).digitChar])
def unhex (s : String) : Bytes :=
  let d := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (d.size / 2)).map fun i => Fin.ofNat 256 (16 * d[2 * i]! + d[2 * i + 1]!)
def fit (n : ℕ) (b : Bytes) : IO (Str n) := let a := b.toArray; pure fun i => a[i.1]!
def nodes (b : Bytes) : IO (List Node) := (List.range (b.length / 32)).mapM fun i => fit 32 (b.drop (32 * i))
def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD "null"
def num (j : Json) (k : String) : ℕ := (j.getObjValD k).getNat?.toOption.getD 0
def arr (j : Json) (k : String) : List Json := ((j.getObjValD k).getArr?.toOption.getD #[]).toList
def check (name mine given : String) : IO Unit := IO.println s!"{if mine = given then "agrees" else "DIFFERS"}  {name}"
def look (T : Std.HashMap String String) (b : Bytes) : IO Node :=
  (T[hex b]?).elim (throw (.userError s!"ref.py did not hash {hex b}")) fun d => fit 32 (unhex d)
variable {Msg : Type} (s : Shape Msg)
def spell (π : s.Proof) : Bytes := .ofFn π.1 ++ (List.ofFn fun i => .ofFn (π.2.1 i)).flatten ++ (π.2.2.map .ofFn).flatten
/-- The inverse of `spell`, which each use checks. -/
def parse (b : Bytes) : IO s.Proof := do
  let v := (← nodes ((b.drop s.n).take (32 * s.v))).toArray
  let π : s.Proof := (← fit s.n b, fun i => v[i.1]!, ← nodes (b.drop (s.n + 32 * s.v)))
  if spell s π = b ∧ s.size π = b.length then pure π else throw (.userError "not the bytes of a proof")
/-- The point with its message as bytes. -/
def coded {v n : ℕ} (w : Msg → Bytes) : Point v n Msg → Point v n Bytes
  | .slot s c => .slot s c | .rand k => .rand k | .start k i => .start k i | .step t a j x => .step t a j x
  | .leaf t c r y => .leaf t c r y | .parent l r => .parent l r | .digest pk c r m t => .digest pk c r (w m) t
  | .output pk c t r y m => .output pk c t r y (w m)

def replay (T : Std.HashMap String String) (w : Msg → Bytes) (read : Bytes → Msg) (j : Json) : IO Unit := do
  let name := str j "name"; let pk : Key ← fit 48 (unhex (str j "pk"))
  let H (p : s.Pt) := look T (coded w p).bytes
  let out (y : Option Node) := y.elim "null" fun y => hex (.ofFn y)
  if str j "seed" ≠ "null" then
    let x ← fit 32 (unhex (str j "seed"))
    check s!"{name}: key" (hex (.ofFn (← key s H x pk.salt))) (str j "pk")
    for r in arr j "requests" do
      let c := num r "slot"; let m := read (unhex (str r "msg"))
      check s!"{name}: proof in slot {c}" ((← prove s H x pk c m).elim "null" fun π => hex (spell s π)) (str r "proof")
      check s!"{name}: output in slot {c}" (out (← eval s H x pk c m)) (str r "out")
  for r in arr j "checks" do
    let y ← verify s H pk (num r "slot") (read (unhex (str r "msg"))) (← parse s (unhex (str r "proof")))
    check s!"{name}: verdict, {str r "what"}" (out y) (str r "out")
end Vrf.Hash.OneInput.Run
open Vrf.Hash Vrf.Hash.OneInput Run in
def main (args : List String) : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile args.head!))
  let T := (arr j "table").foldl (fun T r => T.insert (str r "x") (str r "y")) {}
  for c in arr j "cases" do
    if str c "form" = "ten" then replay (ten (num c "h")) T (be 2 ·) (fun b => .ofNat _ (256 * b[0]!.val + b[1]!.val)) c
    else replay (page Common.Bytes (num c "h")) T id id c
