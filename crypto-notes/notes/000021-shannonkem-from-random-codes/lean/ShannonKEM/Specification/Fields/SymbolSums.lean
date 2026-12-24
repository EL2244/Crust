import ShannonKEM.DecryptionFailures.Steps.BlockBounds
/-! Symbols are added bitwise, so each is its own negative. -/
namespace ShannonKEM.ReedSolomon
variable {κ : Type}

theorem add_self (a : κ → Bit) : a + a = 0 := ZModModule.add_self a

theorem add_add (a b : κ → Bit) : a + b + b = a := by rw [add_assoc, add_self, add_zero]

theorem eq_of {a b : κ → Bit} (e : a + b = 0) : a = b := by rw [← add_add a b, e, zero_add]

theorem bit_add {h : ℕ} (a b : Symbol h) (i : ℕ) : bitAt (a + b) i = bitAt a i + bitAt b i := by
  unfold bitAt; split <;> rfl

end ShannonKEM.ReedSolomon
