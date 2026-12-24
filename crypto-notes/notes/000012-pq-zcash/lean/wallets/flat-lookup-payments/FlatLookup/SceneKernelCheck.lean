import FlatLookup.FlatSceneNonVacuity
/-! Kernel check of the scene. -/
namespace LedgerRules.Safe.Flat
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo
set_option maxRecDepth 100000
def tL : BT Nat := eval% BT.of kS (Demo.calls kS (more tale) tale.toScn)
theorem okL' : okL tale tL = true := by decide +kernel
theorem instL : type_of% (inst okL') := inst okL'
theorem traceL : trace tale = ([11, 27, 19, 11], [[7, 10, 3, 25], [12], [2, 5]],
    [[([7, 10, 3, 25, 10, 3, 25], [7, 10, 3, 25, 10, 3, 25]), ([7, 10, 3, 25], []), ([7, 10, 3, 25], [7, 10, 3, 25])], [([30, 30], [30, 30]), ([30], []), ([12], [12])]]) := by
  decide +kernel
/-- B's session meets the laws of the code. On the chain the ideal lookup is exact and live, and it answers a request for all filed words, which overflows at first, with a place for each. -/
theorem lawL : (sy 2).Law ∧ (sy 2).Exact (rows tale.ch) [] ((sy 2).ideal (rows tale.ch) []) ∧ LookupSessions.Sy.Live (rows tale.ch) ((sy 2).ideal (rows tale.ch) []) ∧
    ∃ rs, (sy 2).asks ((sy 2).ideal (rows tale.ch) []) 0 [((0, 4), ((rows tale.ch).flatMap (filed Pk)).map .inr)] = some rs ∧ (sy 2).t0 < rs.length ∧ ∀ y ∈ rs, y.2.2 ≠ [] := by
  have k : ((sy 2).asks ((sy 2).ideal (rows tale.ch) []) 0 [((0, 4), ((rows tale.ch).flatMap (filed Pk)).map .inr)]).any (fun rs => 1 < rs.length && rs.all (·.2.2 != [])) = true := by
    decide +kernel
  simp only [Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at k
  exact ⟨law kS.ok.on (by decide), LookupSessions.Sy.ideal_exact, LookupSessions.Sy.ideal_live, k⟩
end LedgerRules.Safe.Flat
#print axioms LedgerRules.Safe.Flat.instL
#print axioms LedgerRules.Safe.Flat.traceL
#print axioms LedgerRules.Safe.Flat.lawL
