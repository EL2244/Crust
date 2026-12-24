import Vrf.Hash.Clock.Statement.Game
import Lean.Data.Json
import Std.Data.HashMap
/-! # Replays clocked keys of ref.py

The argument is the file that clock-vectors.sh writes. It lists each input that ref.py gave to SHA-256, with the digest. The
definitions of Vrf/Hash/Clock/Statement run on this table, and a run stops at the first input that ref.py did not hash. -/
namespace Vrf.Hash.Clock.Run
open Common (Bytes)
open Lean (Json)

def hex (b : Bytes) : String := String.ofList (b.flatMap fun x => [(x.val / 16).digitChar, (x.val % 16).digitChar])
def unhex (s : String) : Bytes :=
  let d := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (d.size / 2)).map fun i => Fin.ofNat 256 (16 * d[2 * i]! + d[2 * i + 1]!)
def fit (n : ℕ) (b : Bytes) : IO (Str n) := let a := b.toArray; pure fun i => a[i.1]!
def halves (b : Bytes) : IO (List Half) := (List.range (b.length / 16)).mapM fun i => fit 16 (b.drop (16 * i))
def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD "null"
def num (j : Json) (k : String) : ℕ := (j.getObjValD k).getNat?.toOption.getD 0
def arr (j : Json) (k : String) : List Json := ((j.getObjValD k).getArr?.toOption.getD #[]).toList
def check (name mine given : String) : IO Unit := IO.println s!"{if mine = given then "agrees" else "DIFFERS"}  {name}"
def look (T : Std.HashMap String String) (b : Bytes) : IO Node :=
  (T[hex b]?).elim (throw (.userError s!"ref.py did not hash {hex b}")) fun d => fit 32 (unhex d)
/-- The inverse of `Sig.bytes`, which each use checks. -/
def parse (s : Shape) (b : Bytes) : IO (Sig s) := do
  let c := ((b.drop 16).take s.c.b).foldl (fun a x => 256 * a + x.val) 0; let r := b.drop (16 + s.c.b)
  let v := (← halves (r.take (16 * s.c.v))).toArray
  let σ : Sig s := ⟨← fit 16 b, .ofNat _ (c / s.m), .ofNat _ c, fun i => v[i.1]!, ← halves (r.drop (16 * s.c.v))⟩
  if σ.bytes = b then pure σ else throw (.userError "not the bytes of a signature")

def replay (T : Std.HashMap String String) (s : Shape) (j : Json) : IO Unit := do
  let name := str j "name"; let ρ ← fit 16 (unhex (str j "salt")); let pk ← fit 48 (unhex (str j "pk"))
  let H (p : Point s (Str 48 × Bytes)) := look T (p.bytes ρ)
  let x ← fit 32 (unhex (str j "seed"))
  let mut u ← if str j "leaves" = "null" then do
      let k ← keygen H x; check s!"{name}: roots" (hex (List.ofFn fun c => List.ofFn (k.1 c)).flatten) (str j "roots"); pure k.2
    else do let v := (← halves (unhex (str j "leaves"))).toArray; enter H x 0 fun k => v[k.1]!
  for r in arr j "requests" do
    while u.now < num r "slot" do u ← tick H u
    let (σ, u') ← sign H u (pk, unhex (str r "msg")); u := u'
    check s!"{name}: signature in slot {num r "slot"}" (σ.elim "null" (hex ·.bytes)) (str r "sig")
    check s!"{name}: state after it" s!"{u.now} {hex (.ofFn u.next)} {u.keys.map fun e => s!"{e.1} {hex (.ofFn e.2.1 ++ .ofFn e.2.2)}"}"
      (str r "state")
  for r in arr j "checks" do
    let σ ← parse s (unhex (str r "sig")); let t := num r "slot"
    let y ← root H t (pk, unhex (str r "msg")) σ
    check s!"{name}: root, {str r "what"}" (y.elim "null" fun y => hex (.ofFn y)) (str r "root")
    if let (some y, .str p) := (y, r.getObjValD "upper") then
      let path ← (List.range (s.h - s.g)).mapM fun i => fit 32 ((unhex p).drop (32 * i))
      let z ← climb (fun _ _ a b => look T (Top.wide a b).bytes) 0 (s.tree (σ.key t))
        (← look T (Top.join (← fit 32 (unhex (str r "head"))) y).bytes) path
      check s!"{name}: root of the upper tree" (hex (.ofFn z)) (str r "top")
end Vrf.Hash.Clock.Run
open Vrf.Hash.Clock Run in
def main (args : List String) : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile args.head!))
  let T := (arr j "table").foldl (fun T r => T.insert (str r "x") (str r "y")) {}
  let shapes : List Shape := [⟨.bytes, 4, 1, 3, 3, by decide, by decide, by decide, by decide⟩,
    ⟨.bytes, 4, 1, 2, 3, by decide, by decide, by decide, by decide⟩,
    ⟨.bytes, 2, 8, 8, 9, by decide, by decide, by decide, by decide⟩,
    ⟨.bytes, 1024, 3, 3, 13, by decide, by decide, by decide, by decide⟩,
    ⟨.bytes, 1, 0, 1, 20, by decide, by decide, by decide, by decide⟩,
    ⟨.long, 1024, 3, 3, 13, by decide, by decide, by decide, by decide⟩]
  for (s, c) in shapes.zip (arr j "cases") do replay T s c
