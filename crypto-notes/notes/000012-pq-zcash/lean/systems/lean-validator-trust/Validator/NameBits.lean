import Validator.ValidatorProofs.LedgerBytes
/-! What the short collision event compares. -/
namespace ByteValidator
open ExecLedger in
/-- Two strings have the same `nmf` exactly when bits 1 to 255, counting from 0, agree. -/
theorem nmf_bits (x y : Str) : nmf x = nmf y ↔ val (x.take 32) / 2 = val (y.take 32) / 2 := by
  have b : ∀ z : Str, val (z.take 32) < 256 ^ 32 := fun z => (val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le ..))
  refine ⟨fun e => ?_, fun e => by rw [nmf, nmf, e]⟩
  have := b x; have := b y
  have := le_inj (by omega) (by omega) e
  omega
end ByteValidator
#print axioms ByteValidator.nmf_bits
