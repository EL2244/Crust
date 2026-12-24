import Acceptance.WalletRows.Full
/-! The third census: the last clause of the relation, the dummies' era, cap ≤ w, the odd mask, ke at its cells, all other equations that full admits. -/
namespace ByteValidator
open Src Row
def factsWide : List Fact := moreD.take 31 ++ moreT
def bitsWide (_ : Unit) : List (List Atom) := fbits factsWide ++ (sixB swS 0 ++ (rng2 16 16 (fun i a => [(cell 1 a i 0 false, 1620), (bx 118 0, 16 * i + a)]) ++
  ((List.range 16).flatMap fun i => fstF 7 i :: (List.range 13).map (rndF · 7 i)).flatMap (List.range 8).map))
def Tables.censusWide (T : Tables) : Bool := let S := Std.HashSet.ofList (rng2 T.ne 128 fun e b => nf (T.xat T.E[e]! b))
  (Nat.all 5 fun a _ => T.c 0 (59 + a) = 5 && T.P[59 + a]! = []) && (wideL 0 ++ wideL 2).all (T.lhas 5) && (bitsWide ()).all fun l => S.contains (nf l)
end ByteValidator
