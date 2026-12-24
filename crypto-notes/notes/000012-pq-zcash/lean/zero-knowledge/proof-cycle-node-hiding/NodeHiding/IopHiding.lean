import NodeHiding.HidingPremises
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] [Finite K] [Finite F] (S : Setup K F) (P : Circ F)
theorem iop_hid (hZ : P.Z) : Hid (iop S P) := by
  refine ⟨fun x w w' v h h' _ _ => ?_, fun _ => rfl, fun x w j _ => col_unif S j⟩
  simp only [IOP.p, ← w_map]
  exact congrArg (fun l : Law _ => l.w v.1) (fed_law S hZ h h' v.2)
end NodeHiding
