import Vrf.Ring.Statement.Figures
/-! # Pins for the figures -/
noncomputable section
namespace Vrf.Ring.Witness
/-- Pin: the figure is linear in the calls and in the proofs. -/
theorem figure_pins : figure 1 0 (2 ^ 128) 0 = 1 ∧ figure 1 0 0 (2 ^ 109) = 1 ∧ figure 0 1 (2 ^ 127) 0 = 1 / 4 := by
  norm_num [figure]
end Vrf.Ring.Witness
