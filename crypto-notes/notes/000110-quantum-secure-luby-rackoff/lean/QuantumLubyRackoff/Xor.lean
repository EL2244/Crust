import QuantumLubyRackoff.Definitions

/-! # XOR

The proofs use only that the words form a finite vector space over the field with two elements, so that x + x = 0. -/

namespace QuantumLubyRackoff
variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

attribute [scoped simp] ZModModule.add_self ZModModule.neg_eq_self

@[simp] theorem cancel_xor_left (x y : G) : x + (x + y) = y := by simp [← add_assoc]

@[simp] theorem cancel_xor_right (x y : G) : x + y + y = x := by simp [add_assoc]

/-- Proves an identity between XORs. With hypotheses, use `linear_combination (norm := cancel_xor) h₁ + h₂`. -/
macro "cancel_xor" : tactic => `(tactic| simp only [ZModModule.sub_eq_add, ZModModule.neg_eq_self, add_assoc, add_comm,
  add_left_comm, ZModModule.add_self, cancel_xor_left, add_zero, zero_add])

example (a b c d : G) (h : a + b = c + d) (h' : c = a) : d = b := by linear_combination (norm := cancel_xor) h + h'

theorem card_word (n : ℕ) : (Fintype.card (Word n) : ℝ) = 2 ^ n := by simp

end QuantumLubyRackoff
