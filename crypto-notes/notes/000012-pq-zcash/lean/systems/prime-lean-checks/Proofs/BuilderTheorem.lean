import Proofs.TopTheorem
import Proofs.BuilderHistoryLaws
import Proofs.BuilderHostLaws
import Proofs.MetBuilderKernel
import LedgerSpec.BuilderDials
/-! The same claims for the history with builders. -/
open Classical
namespace PrimeDesign
variable {c : Cfg}
theorem syBuilder : SyH c (histBuilder c) := by constructor <;> dsimp only [histBuilder] <;> sy_go
theorem staysBuilder : Stays histBuilder := stays_of fun c E s ht l t h => by
  change BuilderHist.St at s t
  replace h : Ok E PlanSweep.A (BuilderHist.tick c s ht l) t := h
  simp only [BuilderHist.tick, ok_bind, ok_pure] at h
  obtain ⟨_, _, _, _, rfl⟩ := h; exact List.subset_cons_of_subset _ (List.subset_cons_self _ _)
theorem dial : Dial := claims_of histBuilder_ok (fun _ => syBuilder) hostBuilder liveBuilder metBuilder (fun _ _ _ => rfl) staysBuilder
end PrimeDesign
#print axioms PrimeDesign.dial
