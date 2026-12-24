import Vrf.Hash.SelfSalt.Statement.Witness
import Lean.Data.Json
import Std.Data.HashMap
/-! # Replays the self-salting chain of ref.py

The argument is the file that salt-vectors.sh writes. It lists each input that ref.py gave to SHA-256, with the digest. The
definitions of Vrf/Hash/SelfSalt/Statement run on this table, and a run stops at the first input that ref.py did not hash. -/
namespace Vrf.Hash.SelfSalt.Run
open Common (Bytes)
open Lean (Json)

def hex (b : Bytes) : String := String.ofList (b.flatMap fun x => [(x.val / 16).digitChar, (x.val % 16).digitChar])
def unhex (s : String) : Bytes :=
  let d := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (d.size / 2)).map fun i => Fin.ofNat 256 (16 * d[2 * i]! + d[2 * i + 1]!)
def fit (n : ℕ) (b : Bytes) : IO (Str n) := let a := b.toArray; pure fun i => a[i.1]!
def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD "null"
def num (j : Json) (k : String) : ℕ := (j.getObjValD k).getNat?.toOption.getD 0
def arr (j : Json) (k : String) : List Json := ((j.getObjValD k).getArr?.toOption.getD #[]).toList
def agree (name mine given : String) : IO Unit := IO.println s!"{if mine = given then "agrees" else "DIFFERS"}  {name}"
def look (T : Std.HashMap String String) (b : Bytes) : IO Node :=
  (T[hex b]?).elim (throw (.userError s!"ref.py did not hash {hex b}")) fun d => fit 32 (unhex d)
def two (s : String) : IO (Str 17 × Str 17) := do pure (← fit 17 (unhex s), ← fit 17 ((unhex s).drop 17))
def shown (l : List (Str 17)) : String := hex (l.flatMap .ofFn)
/-- The proof for a slot, whose bytes each use checks. -/
def move (r : Json) : IO (Move (Str 17)) := do
  let p ← two (str r "proof")
  let m := if num r "slot" = num r "seen" + 1 then .next p.1 else .jump (num r "slot" - num r "seen" - 2) p.1 p.2
  if hex m.bytes = str r "proof" then pure m else throw (.userError "not the bytes of a proof")

def replay (T : Std.HashMap String String) (j : Json) : IO Unit := do
  let name := str j "name"; let H (p : Point 17 Bytes) := look T p.bytes; let b := unhex (str j "pk")
  let pk : Key 17 := ⟨← fit 16 b, ← fit 17 (b.drop 16), ← fit 17 (b.drop 33)⟩
  if str j "chain" ≠ "null" then
    let l ← two (str j "last"); let c ← chain H (num j "N") pk.salt l.1 l.2
    agree s!"{name}: chain" (shown c) (str j "chain")
    agree s!"{name}: key" (hex (Key.bytes ⟨pk.salt, c.getD 0 0, c.getD 1 0⟩)) (str j "pk")
  for r in arr j "checks" do
    let s ← two (str r "state")
    let y ← match ← follow (step H pk.salt) (num r "seen") s.1 s.2 [← move r] with
      | some h => do pure (hex (.ofFn (← output H pk (num r "seen" + h.length) (h.getLastD 0) (unhex (str r "msg")))))
      | none => pure "null"
    agree s!"{name}: {str r "what"}" y (str r "out")
  let good := (arr j "checks").filter (str · "out" ≠ "null"); let s ← two (str good.head! "state"); let moves ← good.mapM move
  let h ← if num good.head! "seen" = 0 then check H pk moves else follow (step H pk.salt) (num good.head! "seen") s.1 s.2 moves
  agree s!"{name}: values of the whole run" (h.elim "null" shown) (str j "run")
  for r in arr j "close" do
    let s ← two (str r "state"); let h ← follow (step H pk.salt) (num j "N") s.1 s.2 [.next (← fit 17 (unhex (str r "x")))]
    agree s!"{name}: closing value, {str r "ok"}" (toString h.isSome) (str r "ok")
end Vrf.Hash.SelfSalt.Run
open Vrf.Hash Vrf.Hash.SelfSalt Run in
def main (args : List String) : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile args.head!))
  let T := (arr j "table").foldl (fun T r => T.insert (str r "x") (str r "y")) {}
  for c in arr j "cases" do replay T c
  agree "the strings of Vectors" s!"{hex (Point.bytes (.link (run 16 0) (ix 0x01020304) (run 17 20) (run 17 40)))} {
    hex (Point.bytes (.output ⟨run 16 0, run 17 20, run 17 40⟩ (ix 0x100001) (run 17 60) [7, 8, 9]))}" (str j "strings")
