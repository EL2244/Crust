import Mathlib

/-! # Feistel networks

The halves of a block lie in any abelian group. For bit strings, addition and subtraction are both XOR. -/

namespace Cryptography

variable {G : Type} [AddCommGroup G]

/-- One round with the round function `f`. -/
def feistelRound (f : G → G) : Equiv.Perm (G × G) where
  toFun x := (x.2, x.1 + f x.2)
  invFun y := (y.2 - f y.1, y.1)
  left_inv x := by simp
  right_inv y := by simp

/-- The network that applies the rounds `f 0`, `f 1`, … in this order. -/
def feistel : {r : ℕ} → (Fin r → G → G) → Equiv.Perm (G × G)
  | 0, _ => Equiv.refl _
  | _ + 1, f => (feistelRound (f 0)).trans (feistel fun i => f i.succ)

end Cryptography
