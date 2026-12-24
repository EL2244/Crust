import Vrf.Hash.Audit.Statement.Bytes
import Lean.Data.Json
import Std.Data.HashMap
/-! # Replays the audited table and the audited chain tree of ref.py

The argument is the file that audit-vectors.sh writes. It lists each input that ref.py gave to SHA-256, with the digest. The
definitions of Vrf/Hash/Audit/Statement run on this table, and a run stops at the first input that ref.py did not hash. -/
namespace Vrf.Hash.Audit.Run
open Common (Bytes)
open Lean (Json)

def hex (b : Bytes) : String := String.ofList (b.flatMap fun x => [(x.val / 16).digitChar, (x.val % 16).digitChar])
def unhex (s : String) : Bytes :=
  let d := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (d.size / 2)).map fun i => Fin.ofNat 256 (16 * d[2 * i]! + d[2 * i + 1]!)
def fit (n : ℕ) (b : Bytes) : Str n := let a := b.toArray; fun i => a[i.1]!
def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD "null"
def num (j : Json) (k : String) : ℕ := (j.getObjValD k).getNat?.toOption.getD 0
def arr (j : Json) (k : String) : List Json := ((j.getObjValD k).getArr?.toOption.getD #[]).toList
def agree (name mine given : String) : IO Unit := IO.println s!"{if mine = given then "agrees" else "DIFFERS"}  {name}"
/-- The strings of ref.py. Labels are letters, and chain c and step j are one number. -/
def letters {k : Kind} : Pt k Half Bytes → Bytes
  | .wide (.secret s c) => 115 :: (.ofFn s ++ be 4 c)
  | .wide (.step x) => 99 :: .ofFn x
  | .wide (.leaf t c x) => 108 :: (.ofFn t ++ be 4 c ++ .ofFn x)
  | .wide (.output pk c j x m) => 121 :: (.ofFn (keyStr pk) ++ be 4 (c * k.L + j - 1) ++ .ofFn x ++ be 8 m.length ++ m)
  | .narrow t a x => 110 :: (.ofFn t ++ be 4 a ++ .ofFn x)
  | _ => []

def replay (T : Std.HashMap String String) (j : Json) (k : Kind) : IO Unit := do
  let H (p : Pt k Half Bytes) : IO Node := let b := hex (letters p)
    (T[b]?).elim (throw (.userError s!"ref.py did not hash {b}")) fun d => pure (fit 32 (unhex d))
  let name := str j "name"; let b := unhex (str j "pk"); let seed := fit 32 (unhex (str j "seed")); let ρ := fit k.own b
  let heads ← (List.finRange (2 ^ k.h)).toArray.mapM fun c => secret H seed (c, k.first) >>= head H ρ (c, k.first)
  let v : k.Heads := fun c => heads[c.1]!
  agree s!"{name}: heads" (hex (headBytes v)) (str j "heads")
  let pk ← audit H ρ v (fit 16 (b.drop k.own))
  agree s!"{name}: key" (hex (.ofFn (keyStr pk))) (str j "pk")
  for r in arr j "checks" do
    have : NeZero k.L := ⟨k.first.pos.ne'⟩
    let p : k.Pos := (.ofNat _ (num r "pos" / k.L), .ofNat _ (num r "pos" % k.L)); let q := unhex (str r "proof")
    let π : k.Proof := (fit _ q, (List.range ((q.length - k.size) / 16)).map fun i => fit 16 (q.drop (k.size + 16 * i)))
    if str r "honest" = "yes" then
      agree s!"{name}: proof at {num r "pos"}" (hex (wire (← secret H seed p, ← path (th H pk.2.1) join k.h v p.1))) (hex q)
    let y ← if ← opens H pk p π then (hex <| .ofFn ·) <$> output H pk p π.1 (unhex (str r "msg")) else pure "null"
    agree s!"{name}: {str r "what"}" y (str r "out")
end Vrf.Hash.Audit.Run
open Vrf.Hash Vrf.Hash.Audit Run in
def main (args : List String) : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile args.head!))
  let T := (arr j "table").foldl (fun T r => T.insert (str r "x") (str r "y")) {}
  replay T (j.getObjValD "table6") (.table 6 (by decide))
  replay T (j.getObjValD "chains") (.chains ⟨3, 5, by decide, by decide⟩ (by decide))
