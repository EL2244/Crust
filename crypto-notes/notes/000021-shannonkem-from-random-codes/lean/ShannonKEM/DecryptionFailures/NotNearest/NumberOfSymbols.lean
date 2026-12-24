import ShannonKEM.DecryptionFailures.Steps.BlockBounds
import ShannonKEM.DecryptionFailures.PackedTables.SumOverBlocks
/-! This file proves `card_sy`: the type `Symbol u` of symbols with `u` bits has exactly `2 ^ u`
elements. -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Up
open Classical Counting ShannonKEM.NoiseLaw Sum
theorem card_sy (u : ℕ) : (Nat.card (Symbol u) : ℚ) = (2 ^ u : ℕ) := by simp
end ShannonKEM.ReedSolomon.Up
