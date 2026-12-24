import Foundations.Prob.LinearHash
import Foundations.PolyTime.Bits.Space

/-! Polynomial-time computability of linear and affine hashing. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {X W : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Coded (W a)] [∀ a, Finite (W a)] {x : ∀ a, X a}

@[ptime] theorem PTime.linearHash {B : ∀ a, Idx (X a) → W a → F2} (hX : PBits e X) (hW : Listed e W) (hB : PTime e B)
    (hx : PTime e x) : PTime e fun a => linearHash (B a) (x a) := by
  have := hB.listed
  unfold Pke.linearHash
  ptime

@[ptime] theorem PTime.affineHash {k : ∀ a, HashKey (X a) (W a)} (hX : PBits e X) (hW : Listed e W) (hk : PTime e k)
    (hx : PTime e x) : PTime e fun a => affineHash (k a) (x a) := by
  unfold Pke.affineHash
  ptime

end Pke.Unif
