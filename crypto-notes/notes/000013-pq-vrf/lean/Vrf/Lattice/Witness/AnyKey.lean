import Vrf.Lattice.Proof.Sets
import Vrf.Lattice.Witness.Proof.Honest
/-! # Controls for Theorems 1 and 2 -/
namespace Vrf.Lattice.Witness
open UniqueProof (sets)
theorem blankProofs : Sets Blanks := onSets fun _ => blanks
theorem checkNeeded : Sets fun P => ∀ rule, Unchecked P rule := onSets fun _ => unchecked
theorem guessingAttains : Sets fun P => ∀ rule, Guessing P rule := onSets fun _ => guessing
theorem truthVaries : Sets Varies := onSets fun P h => varies (sets P h).1.stream
theorem truthIsHonest : Sets fun P => ∀ rule, TrueIsHonest P rule := onSets fun P h rule => trueIsHonest rule (sets P h).1 (sets P h).2
end Vrf.Lattice.Witness
