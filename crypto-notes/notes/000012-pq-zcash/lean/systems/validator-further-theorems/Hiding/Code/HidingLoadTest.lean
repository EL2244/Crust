import Validator.ValidatorParts.Tab
/-! The load test for hiding: slots differ; entries 1600-1619 are unread; 1620 is read on the word's cells only. -/
namespace ByteValidator
def offH (m : Nat) (l : List Piece) : Bool := l.all fun p => p.s + p.n ≤ 1600 || m ≤ p.s
def Tables.blind (T : Tables) : Bool := (T.g.size.all (fun k _ => T.slot[T.g[k]!]! = k) && T.TN ≤ 1536) &&
  T.loc.all (·.L.all fun z => offH 1621 T.lp[z.pat]!) && T.E.all (·.E.all fun z => offH 1620 T.xp[z.pat]! &&
    (offH 1621 T.xp[z.pat]! || let n := 32 * (4 * z.h + z.s) + z.i; z.a < 16 && T.slot[n]! < T.nO && T.g[T.slot[n]!]! = n))
end ByteValidator
