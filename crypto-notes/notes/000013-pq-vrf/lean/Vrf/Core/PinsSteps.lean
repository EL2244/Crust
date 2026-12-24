import Vrf.Core.Proof.PinsGoals
/-! # Pins for all systems and schemes: the theorems -/
namespace Vrf.Core
open Pins
theorem pinsSteps : Masses ∧ Logs ∧ RealSteps ∧ Guesses ∧ TestSteps ∧ IdealSteps ∧ Word ∧ Derived :=
  ⟨masses, logs, realSteps, guesses, testSteps, idealSteps, word, derived⟩
theorem pinsGoals : Crowds ∧ Lasting ∧ Kept ∧ Goals ∧ Rates ∧ Nearby ∧ Paths ∧ Draws ∧ Tosses :=
  ⟨crowds, lastingUsers, kept, goals, rates, nearby, paths, draws, tosses⟩
end Vrf.Core
