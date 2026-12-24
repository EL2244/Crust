import Validator.Prim
namespace ByteValidator.CallFormat
theorem masks : (∀ a b : Byte, ((a &&& 240) + (b - (b &&& 240))) &&& 240 = a &&& 240 ∧ ((a &&& 252) + (b - (b &&& 252))) &&& 252 = a &&& 252) ∧
    (∀ b : Byte, b &&& 240 = b ∨ b &&& 252 = b → b.1 % 4 = 0) ∧ ∀ b : Byte, (b.1 &&& 240 = b.1 → b &&& 240 = b) ∧ (b.1 &&& 252 = b.1 → b &&& 252 = b) := by
  decide +kernel
end ByteValidator.CallFormat
