import NoisyXor.Notions
import Shared.Probability.Fourier.Definitions

/-! # Predicting one more parity

The reduction of Section 9 has two halves, which meet at a predictor. It reads a batch of parity samples and one more tuple,
and guesses the true value of that tuple. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography

/-- `M` parity samples, for a key with one block of `2 ^ u` bits for each element of `H`. -/
abbrev Batch (H : Type) (u M : ℕ) : Type := Fin M → (H → Str u) × F2

/-- The correlation of a predictor with the true value, for a uniform key and a uniform tuple. -/
def correlation {H : Type} [Fintype H] {u M : ℕ} (μ : ℝ) (C : Batch H u M × (H → Str u) → F2) : ℝ :=
  (unif (H → Str u → F2)).ex fun x => ((paritySample μ x).iid (Fin M)).ex fun batch =>
    (unif (H → Str u)).ex fun a => bitSign (C (batch, a) + ∑ h, x h (a h))

end NoisyXor.Parities
