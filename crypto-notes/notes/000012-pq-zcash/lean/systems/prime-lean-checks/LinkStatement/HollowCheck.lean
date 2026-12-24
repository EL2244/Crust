import LinkStatement.RowsToSafe
/-! The check carries the claim. All other hypotheses of Whole hold together at the real parameters, with none of its four breaks, on a chain that takes more
from the pool than was put in. So Whole is false of a check that passes every file. -/
namespace PrimeDesign.CircuitLink
def Hollow : Prop := (∃ (P : Arx) (cv : Nat → W) (S : HashSigner.Par), ∃ M reg E, ∃ es : List Entry, ∃ hs acc bs N r,
  let z : Cf := ⟨P.cmp, cv⟩; let ns := es.map (·.toNode)
  let L := (world cf (histFile cf) acc bs [] N).log E ++ fixed.log E ++ (ns.flatMap (·.sigs)).map (fun p => .sig 1 p.1 p.2) ++
    r.owed.map fun s => .call (.hd, [15, s.1, s.2])
  Frames z E ∧ HashSigner.Scheme P.full S E ∧ (world cf (histFile cf) acc bs [] N).run E = some r ∧ Proved z M reg es ∧
  (∀ s ∈ r.owed, ∃ l ∈ hs, l.length = 172 ∧ wd l 6 = swap (E.H (.hd, [15, s.1, s.2])) ∧ (hdr z l).2 ∈ es.map (wd ·.pub 1)) ∧
  ¬ Twin z es hs ∧ ¬ Clash z ns L ∧ ¬ Cross z E ns L ∧ ¬ Pair E L ∧ r.ch.pool < 0) ∧ ¬ Whole fun _ _ _ _ _ => true
end PrimeDesign.CircuitLink
