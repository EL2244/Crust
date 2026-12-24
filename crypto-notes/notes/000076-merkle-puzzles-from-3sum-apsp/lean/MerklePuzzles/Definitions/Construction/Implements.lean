import MerklePuzzles.Definitions.Security

/-! # Implementations (compare Definition 9.3) -/

namespace MerklePuzzles
open Filter

/-- Fair coins cannot give an exactly uniform residue modulo an odd prime. So an *implementation* of a protocol, which
has the same messages and the same last step, may draw its messages from distributions that are negligibly different. -/
structure Implements (n : ℕ → ℕ) {First Secret Second : ℕ → Type}
    (real ideal : ∀ N, Protocol (First N) (Secret N) (Second N)) : Prop where
  alice : ∀ C : ℝ, ∀ᶠ N in atTop, Close (n N ^ (-C)) (ideal N).alice (real N).alice
  bob : ∀ C : ℝ, ∀ᶠ N in atTop, ∀ message, Close (n N ^ (-C)) ((ideal N).bob message) ((real N).bob message)
  aliceBit : ∀ N, (real N).aliceBit = (ideal N).aliceBit

end MerklePuzzles
