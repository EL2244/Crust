import LedgerRules.SigBytesPairs
import LedgerRules.SigBytesLayout
import LedgerRules.GateRelation
/-! A test. Arguments: seed, message and ledger identifier, 32 bytes each in hexadecimal.
Prints the public key, the signature in its wire form, and whether the verifier accepts it. -/
open ChainSigSet Leaf TowerField CompiledCircuits
def nibble (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def unhex : List Char → List Nat
  | a :: b :: r => (16 * nibble a + nibble b) :: unhex r
  | _ => []
def readDigest (s : String) : Dg := let b := unhex s.toList; ofL ((List.range 4).map fun i => le ((b.drop (8 * i)).take 8))
def hex (n : Nat) (w : K) : String := String.join ((List.range n).map fun i =>
  let b := w.toNat / 256 ^ i % 256; String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)])
def hexWords (l : List K) : String := String.join (l.map (hex 8))
def wire (g : Sig K) : String := hexWords (g.p.l ++ g.r.l ++ g.fors.flatMap fun u => flat (u.1 :: u.2)) ++
  String.join (g.lays.map fun u => hex 4 u.ctr ++ hexWords (flat u.vs ++ flat u.path))
def main (a : List String) : IO Unit := do
  let (seed, m) := (readDigest (a.getD 0 ""), readDigest (a.getD 1 ""))
  let S := Set.of realC (readDigest (a.getD 2 "")) std
  let vk := keyOf realC S seed 0
  IO.println (hexWords vk.l)
  if let some g := signOf realC S m seed 0 0 then
    IO.println (wire g)
    IO.println (verify realC S vk m g)
