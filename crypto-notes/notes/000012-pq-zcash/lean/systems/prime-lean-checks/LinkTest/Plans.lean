import LinkTest.AnchorRows
import LinkTest.RelationPrograms
import LinkTest.SyncReads
import LinkTest.PlanLoading
import LinkTest.WideCircuits
namespace PrimeDesign.CircuitLink
def planG : Plan := ⟨fun X f => if 255 < f.one ∨ 12 < f.kid.length then [] else nth 5 0 X f, [], fun ks => (small[[26, 27, 16, 24, 21].getD (ks.headD 0) 0]?).toList.map (·.go)⟩
def plans : List Plan := [planCells, planG, planR, planWr, planWc, planWk, planS 97, planSg]
def theLoad : (File → Hint) → Cf → File → Option Form := loadAll plans
end PrimeDesign.CircuitLink
