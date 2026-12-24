import NoisyXor.Pads.Splitting.ThreeParts
import ThreeXors.Quantum.ExtraGates.LargerCircuits
import ThreeXors.Quantum.ExtraGates.Lift

/-! # Proposition 8.6, copied for attackers with extra gates

The copy of `X` is called `Lifted.m….X`, with a digit for each circuit in `X`, which is 1 if that circuit gets the gates.
The kernel checks each copy as it is added. -/

lift_to_extra_gates Lifted : NoisyXor.Pads.Splitting.three_parts_give_pads
