import Vrf.Vole.Endings.Complete
import Vrf.Vole.Statement.EndingsQuantum
/-! # Completeness for each ending on a running transcript -/
noncomputable section
namespace Vrf.Vole
open Classical Common
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (μ : Ending X) (e : Script R X.Salt ↪ X.D)
theorem Ending.plain_running : (μ.running R e).Plain :=
  ⟨fun _ _ _ _ => trivial, fun _ => noDraw_call _, fun _ _ _ _ => trivial, fun _ _ => noDraw_call _, fun _ _ _ => trivial,
    fun _ => μ.noDraw_chi _, fun _ _ _ => by cases μ <;> trivial, fun _ _ => μ.noDraw_last ..⟩
theorem Ending.quiet_running : (μ.running R e).Quiet (·.digest.isSome) :=
  ⟨fun _ _ _ _ => trivial, fun _ => .call_zero rfl _, fun _ _ _ _ => trivial, fun _ _ => .call_zero rfl _, fun _ _ _ => trivial,
    fun _ => μ.quiet_chi rfl, fun _ _ _ => by cases μ <;> trivial⟩
theorem endRunComplete : EndRunComplete := ⟨fun _ μ e _ _ _ _ _ _ _ ok hS hR hU hK =>
  μ.complete_on (μ.plain_running e) (μ.quiet_running e) e rfl (fun _ _ => rfl)
    (leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split <;> first | exact noDraw_call _ | trivial)
    (fun _ _ _ => quiet_allD fun _ => quiet_growTree (fun _ _ _ => by split <;> first | exact .call_zero rfl _ | trivial) ..)
    ok hS hR hU hK _ _ _, fun _ μ e _ _ _ _ _ _ _ ok hS hR hU hK =>
  μ.complete_on (μ.plain_running e) (μ.quiet_running e) e rfl (fun _ _ => rfl)
    (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _)
    (fun _ _ _ => quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ =>
      quiet_bind (Tr.quiet_grow (fun _ _ => .call_zero rfl _) ..) fun _ => trivial) ok hS hR hU hK _ _ _⟩
end Vrf.Vole
