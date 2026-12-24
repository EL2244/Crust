import LedgerRules.SigWordsLayout
import LedgerRules.GroundSigSigner
import LedgerRules.GateRelation
/-! A test vector as words: ledger identifier, seed, message, public key (four words each), then the signature. -/
namespace WideSignerLink
open TowerField Leaf CompiledCircuits WordSigSet
def four (l : List K) (o : Nat) : Dg := ⟨l.getD o 0, l.getD (o + 1) 0, l.getD (o + 2) 0, l.getD (o + 3) 0⟩
def layers : List Nat → List K → List (Lay K)
  | [], _ => []
  | h :: r, l => ⟨l.headD 0, thr 77 (l.drop 1), thr h (l.drop 232)⟩ :: layers r (l.drop (232 + 3 * h))
/-- the inverse of Sig.words at the set std -/
def parse (l : List K) : Sig K :=
  ⟨four l 0, four l 4, (List.range 26).map fun i => let u := thr 9 (l.drop (8 + 27 * i)); (u.headD (0, 0, 0), u.tail), layers (std.drop 5).reverse (l.drop 710)⟩
/-- the verifier on a vector -/
def accepts (c : Cf) (l : List K) : Bool := verify c (Set.of c (four l 0) std) (four l 12) (four l 8) (parse (l.drop 16))
/-- bit b of word i flipped -/
def flip (l : List K) (i b : Nat) : List K := l.modify i (· ^^^ .twoPow 64 b)
end WideSignerLink
