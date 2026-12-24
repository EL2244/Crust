import Planted.ChainFacts
import Planted.Leak
import Planted.PricedRuns
/-! The failures, and the runs on which Priced holds, with no fact on H left as a hypothesis. -/
namespace ByteValidator.PlantedCases
open Kernel
attribute [local instance] Option.decidableExistsMem
fast unlike w0 Wallet.note Note.kx
theorem factE : Clean (npubs c0 ⟨0, [], [], [], []⟩ ⟨[], [], [], []⟩) := parted_ok (by fast_decide)
theorem w0_fits : w0.Fits c0 := ⟨by decide, by decide, by decide, unlike_ok (s := w0.s ++ c0.pid) (by fast_decide)⟩
variable {W : Warden}
/-- A guard on a value of G stored in the files fails, if the side condition lets one of the four chains pass; so it fails with none. -/
theorem file_loses {A} (h : A c0 oA.1 ∨ A c0 oB.1 ∨ A c0 oD.1 ∨ A c0 (oC .pad).1) : ¬ Joined (gw W A stored) :=
  file_fails (h.imp (⟨factA, ·⟩) (.imp (⟨factB, ·⟩) (.imp (⟨factD, ·⟩) (⟨factC, ·⟩))))
theorem open_loses : ¬ Joined (gw W (fun _ _ => True) stored) := file_loses (.inl trivial)
theorem idle_loses : ¬ Joined (idleW W) := idle_fails W w0_fits
/-- Priced holds for theZ on the empty chain. -/
theorem empty_holds {U} {X : World theZ U} (h : Still X fun o => o.bs = [] ∧ o.N = ⟨[], [], [], []⟩) (l : 2 ^ 140 ≤ X.N) (n b) : X.Priced n b :=
  empty_priced factE h l n b
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.open_loses
#print axioms ByteValidator.PlantedCases.idle_loses
#print axioms ByteValidator.PlantedCases.empty_holds
