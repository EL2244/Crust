import Vrf.Lattice.Exec.Tables
import Vrf.Lattice.Exec.Hash
import Standards.Fips180.Fast
import Lean.Data.Json
/-! # Replays vectors.json, tight_vectors.json and cleanroom/more_vectors.json

Arguments: the file, the category or `tight`, and the numbers of the proofs to make. With no numbers it makes all other checks. -/
namespace Vrf.Lattice.Exec.Run
open Common (Bytes)
open Lean (Json)

/-! ## Strings, and SHA-256 of note 000014 for the digests of the vectors -/
def hex (b : Bytes) : String := String.ofList (b.flatMap fun x => [(x.val / 16).digitChar, (x.val % 16).digitChar])
def unhex (s : String) : Bytes :=
  let d := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (d.size / 2)).map fun i => Fin.ofNat 256 (16 * d[2 * i]! + d[2 * i + 1]!)
def sha (b : Bytes) : String :=
  let m := b.map (BitVec.ofFin (w := 8))
  if h : m.length < 2 ^ 61 then hex ((Standards.Fips180.SHA256.bytes m h).toList.map (·.toFin)) else "too long"
def digest (l : List ℤ) : String := sha ((",".intercalate (l.map toString)).toUTF8.toList.map (·.toFin))

/-! ## The runner -/
def check (name : String) (mine given : String) : IO Unit := do
  IO.println s!"{if mine = given then "agrees" else "DIFFERS"}  {name}"; (← IO.getStdout).flush
def need {α : Type} (a : Option α) : IO α := match a with | some a => pure a | none => throw (.userError "a stream ran out")
def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD "null"
def arr (j : Json) (k : String) : Array Json := (j.getObjValD k).getArr?.toOption.getD #[]
def input (s : String) : Input := let x := unhex s; if h : x.length < 2 ^ 64 then ⟨x, h⟩ else ⟨[], by decide⟩
def seedOf (s : String) : Seed := fun i => (unhex s).getD i 0
def show' (o : Option (Vector (Fin 256) 32)) : String := match o with | some v => hex v.toList | none => "null"
def matList {r n n' : ℕ} (A : Mat r n n') : List ℤ := (List.ofFn fun a => Blocks.list (A a)).flatten
def reason {P : Params} : Verdict P → String
  | .walk => "walk" | .bound => "bound" | .guard => "guard" | .passed _ none => "code" | .passed .. => "done"
def sums (f : Table) : List ℤ := (List.range (f.length + 1)).map fun s => f.below s
def each (j : Json) (k : String) (l : List (Unit → List ℤ)) : IO Unit := do
  for (g, f) in (arr j k).toList.zip l do check k (digest (f ())) (g.getStr?.toOption.getD "")

def digests (P : Params) (H : Hash) (T : Lits) (A : Shared P) (k : Key P) (j : Json) : IO Unit := do
  check "pk" s!"{k.pk.length} {sha k.pk}" s!"{j.getObjValD "pk_bytes"} {str j "pk_sha256"}"
  for (n, l) in [("Gc", T.gc.map Int.ofNat), ("Gz", T.gz.map Int.ofNat), ("Fc", sums T.F.c), ("Fz", sums T.F.z)] do
    check n (digest l) (str (j.getObjValD "tables") n)
  each j "matrices" [fun _ => matList A.A1, fun _ => matList A.A2, fun _ => matList A.A3, fun _ => matList A.A4,
    fun _ => matList A.A5, fun _ => matList A.A6]
  let S := k.S
  each j "secrets" ([S.s0.list, S.s1.list, S.s2.list, S.s3.list, S.s4.list, S.s5.list, S.k.list].map fun l _ => l)
  each j "noises" ([S.e1.list, S.e2.list, S.e3.list, S.e4.list, S.e5.list, S.e6.list, S.e7.list].map fun l _ => l)
  let f := j.getObjValD "first_proof"; let x := input ""
  let b ← need (inputVec P H k.pk x)
  check "w" (toString ((dot b S.k).toList.map fun a => "0x" ++ String.ofList (Nat.toDigits 16 a.toNat)))
    (toString ((arr f "w").toList.map fun a => a.getStr?.toOption.getD ""))
  let t ← need (ask P H (hashIn P k.pk x 3 (List.ofFn k.seed ++ List.replicate 34 0)) (P.coin * P.draws))
  let y := (drawState (P := P) T (pad t _)).view
  check "first_state" (digest (List.ofFn (low y.1) ++ y.2.1.list ++ y.2.2.1.list ++ y.2.2.2.list)) (str f "first_state")
  let proof := unhex (str ((arr j "proofs").getD 0 .null) "proof"); let claim := proof.drop P.body
  let r := decode T.F k.K (proof.take P.body); let c (j : Fin P.T) := r.1.1[j]
  check "c" (digest (List.ofFn (low c))) (str f "c")
  check "z" (digest (viewV r.1.2.1).list) (str f "z")
  check "z_after_layer_2" (digest (viewV r.1.2.2).list) (str f "z_after_layer_2")
  let z := (fan k.K (low c) (viewV r.1.2.2)).f6
  check "responses" (digest ((List.range P.T).flatMap fun j => (z.view j).list)) (str f "responses")
  let m := (cells k.K7 b claim c z.view).message claim
  check "message" (sha m) (str f "message_sha256")
  let ch ← need (challenge (P := P) H k.pk x m)
  check "challenge" (hex (pack 1 (ch.toList.map Int.toNat))) (str f "challenge")

def replay (P : Params) (T : Lits) (j : Json) (which : List ℕ) : IO Unit := do
  let H := shakeAt P
  let A ← need (shared P H)
  let k ← need (expandSeedWith P H A (seedOf (str j "seed")))
  if which.isEmpty then
    if str j "pk_sha256" ≠ "null" then digests P H T A k j
    check "step 1 of Verify" (toString (keyOk P k.pk)) "true"
    let pub ← need (readPublic P H A k.pk)
    for e in arr j "proofs" do
      let n := (str e "x").length / 2
      check s!"Evaluate on {n} bytes" (show' (evaluate H k (input (str e "x")))) (str e "output")
      check s!"Verify on {n} bytes" (show' (← need (verifyWith H T.F pub (input (str e "x")) (unhex (str e "proof"))))) (str e "output")
    for e in arr j "edges" do
      let x := input (str e "x"); let proof := unhex (str e "proof")
      let o ← if str e "seed" = "null" then need (verifyWith H T.F pub x proof) else do
        let pk := (← need (expandSeedWith P H A (seedOf (str e "seed")))).pk
        let n := ((e.getObjValD "pk_offset").getNat?).toOption.getD 0; let patch := unhex (str e "pk_patch")
        let pk := pk.take n ++ patch ++ pk.drop (n + patch.length)
        check "patched key" (sha pk) (str e "pk_sha256")
        need (verifyOn P H T.F A pk x proof)
      check s!"edge: {str e "case"}" (show' o) (str e "output")
  for i in which do
    let e := (arr j "proofs").getD i .null
    let r ← need (prove H T (rule P) k (input (str e "x")) (seedOf (str e "rnd")))
    check s!"Prove {i}: refusals" (toString (r.2.2.map reason))
      (toString ((arr e "refused").toList.map (·.getStr?.toOption.getD "") ++ ["done"]))
    check s!"Prove {i}: proof" (hex (r.1.getD [])) (str e "proof")
end Vrf.Lattice.Exec.Run

open Vrf.Lattice Exec in
def main (args : List String) : IO Unit := do
  let j := (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile args[0]!))).getObjValD args[1]!
  let which := (args.drop 2).map String.toNat!
  match args[1]! with
  | "1" => Run.replay cat1 lits1 j which
  | "3" => Run.replay cat3 lits3 j which
  | "5" => Run.replay cat5 lits5 j which
  | "tight" => Run.replay tight litsTight j which
  | _ => throw (.userError "no such set")
