import Vrf.Lattice.Proof.Sets
import Vrf.Lattice.Witness.Proof.Games
/-! # Controls and pins for late inputs, honest keys and gaps -/
namespace Vrf.Lattice.Witness
theorem lateNeedsCheck : Sets fun P => ∀ rule, Steered P rule := onSets fun _ h rule => steered rule h
theorem honestNeedsCheck : Sets fun P => ∀ rule, Lied P rule := onSets fun _ h rule => lied rule h
theorem seedFindsGap : ∀ P rule, Spoiled P rule := fun _ => spoiled
theorem budgetsCovered : ∀ P rule, Covered P rule := fun _ => covered
end Vrf.Lattice.Witness
