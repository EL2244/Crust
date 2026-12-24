import Validator.NameBits
import Validator.Statement
/-! The short collision event of `supply`, in bits of the hash. -/
namespace ByteValidator
/-- The event is that two strings of the run have hashes that agree on bits 1 to 255, counting from 0. -/
theorem short_bits {V T} (Γ : Game V) (ω : Tape T) : Γ.Short ω ↔
    ∃ s s', Γ.Known ω s ∧ Γ.Known ω s' ∧ s ≠ s' ∧ val ((H s).take 32) / 2 = val ((H s').take 32) / 2 := by
  simp only [Game.Short, Pair, nmf_bits]
end ByteValidator
#print axioms ByteValidator.short_bits
