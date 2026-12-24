import Ledger.FixedHashGame
import PrunedLedger.PairedMoves
/-! The key table of fixed_hash_bound -/
namespace PrunedLedger
open Hide KeyedHops
def keyPos : Tag → Nat | .pk | .pad => 1 | _ => 0
def hasKey : Tag → Bool
  | .key | .co | .nk | .mk | .pk | .nf | .rng | .rk | .cell | .pad | .own | .cm => true | _ => false
/-- z under co, rcm under mk, pk under own -/
def parts : Tag → Option Nat | .co => some 1 | .mk => some 2 | .own => some 1 | _ => none
/-- the order of a node as a key (sk is 1), or 0 -/
def kind : Tag → List Ref → Nat
  | .key, [_, .w 4] => 2 | .key, [_, .w 3] => 3 | .key, [_, .w 2, _] => 4 | .nk, _ => 5 | .mk, _ => 6
  | .co, a => match a.getLast? with
    | some (.w n) => if n % 8 = 6 then 7 else if n % 8 = 2 then 10 else if n % 8 = 3 ∨ n = 23 then 11 else 0
    | _ => 0
  | .rng, _ => 8 | .rk, _ => 9 | .own, _ => 12 | _, _ => 0
/-- a point under a tag of the kind that honest code never asks -/
def vacant (j : Nat) : Tag × List Nat :=
  ([.key, .key, .key, .co, .mk, .pk, .nf, .rng, .rk, .cell, .pad, .own, .cm].getD j .cm, [])
/-- names: kind and number; seeds have kind 1, the z kind 13 -/
abbrev Nm (Z : Nat) := Fin 14 × Fin (Z + 1)
def tbl (Z : Nat) : Tbl Tag (Nm Z) := ⟨keyPos, hasKey, parts,
  fun i => (if i % 2 = 0 then 1 else 13, .ofNat _ (i / 2)), fun i t a => (.ofNat _ (kind t a), .ofNat _ i)⟩
/-- all keys, the first to be replaced last in the list -/
def keyList (Z : Nat) : List (Nm Z) :=
  ((List.range' 1 12).flatMap fun j => (List.finRange (Z + 1)).map fun i => (Fin.ofNat _ j, i)).reverse
end PrunedLedger
