import ShannonKEM.DecryptionFailures.PackedTables.BinomialTable
/-! This file proves `tot_if`: if each of `n` inner blocks contributes `m` when it satisfies a
predicate `W`, such as being erased or altered, and zero otherwise, then the sum is `m` times the
number of blocks that satisfy `W`. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Classical Counting ShannonKEM.Tables ShannonKEM.Tables.Metrics
/-- If each block with the property `W` contributes `m`, the total is `m` times their number. -/
theorem tot_if (m : ℕ) {n : ℕ} (W : Fin n → Prop) [DecidablePred W] :
    (∑ i, if W i then m else 0) = cn W * m := by
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_eq_card_subtype]; rfl
end ShannonKEM.NoiseLaw
