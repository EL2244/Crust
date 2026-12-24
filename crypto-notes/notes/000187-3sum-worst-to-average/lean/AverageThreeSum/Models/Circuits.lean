import AverageThreeSum.Models.Implements
import MerklePuzzles.Models.Circuits

/-!
# The model `circuits` implements size

A family of circuits has a separate member for each size. So it can be run at any size, and any number can be built into
it.
-/

namespace AverageThreeSum
open MerklePuzzles Filter

attribute [local instance low] Written.same
attribute [local instance] Scale.polynomial circuits

theorem circuits_know {m : ℕ → ℕ} {a : ℝ} (grows : Grows m a) : KnownLength m a :=
  ⟨Circuits.HasCircuits.single grows.poly, grows⟩

theorem circuits_implement : Implements .size where
  realized cheap _ large size lt input :=
    have small := large.eventually cheap
    have size := size.mono lt.le
    have output := circuits_know (size.of_eventually_le (small.mono fun _ h => le_of_add_le_right h.1))
    circuits_measures.realized input output (small.mono fun _ h => by rw [InSize, Nat.floor_natCast]; exact h.2)
      (circuits_know size) (.of_forall fun _ => le_rfl)
  atMost {_ _ _ _ _ _ τ} realized _ lt input output :=
    have gates := circuits_measures.cost input output realized lt
    have wires := (Grows.add (hf := input.grows) (hg := output.grows)).le τ (max_lt lt lt)
    (wires.mono fun _ => Nat.le_floor).and gates

end AverageThreeSum
