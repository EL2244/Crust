import ShannonKEM.DecryptionFailures.Steps.BlockBounds
/-! The number of polynomials with a given support, by the MDS property. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open ShannonKEM.NoiseLaw ShannonKEM.NoiseLaw.Packed ShannonKEM.Tables.Metrics
namespace Up
/-- At most this many nonzero polynomials are nonzero exactly in a given set of `w` blocks, if `e`
blocks are redundant. -/
def cf (h e w : ℕ) : ℕ := cond (w.ble e) 0 (2 ^ (h * (w - e)))
end Up
open Up
end ShannonKEM.ReedSolomon
