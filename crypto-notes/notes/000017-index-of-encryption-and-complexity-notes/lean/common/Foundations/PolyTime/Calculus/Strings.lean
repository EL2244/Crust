import Foundations.Bits.Binary
import Foundations.Bits.Strings
import Foundations.PolyTime.Calculus.Algebra
import Foundations.PolyTime.Calculus.Finset

/-! Rules concerning bit strings: listing all strings, taking halves, the weight, and binary numbers. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {m n : α → ℕ}

/-- The bit strings of length `n a` form a listed type, provided their number `2 ^ n a` is small. -/
theorem Listed.cube (hn : PTime e n) (bd : PBound e fun a => 2 ^ n a) : Listed e fun a => Fin (n a) → F2 :=
  .words hn bd

@[ptime] theorem PTime.left {z : ∀ a, Fin (m a + n a) → F2} (hm : PTime e m) (hz : PTime e z) :
    PTime e fun a => Pke.left (z a) := by
  unfold Pke.left
  ptime

@[ptime] theorem PTime.right {z : ∀ a, Fin (m a + n a) → F2} (hm : PTime e m) (hn : PTime e n)
    (hz : PTime e z) : PTime e fun a => Pke.right (z a) := by
  unfold Pke.right
  ptime

@[ptime] theorem PTime.hammingNorm {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {b : ∀ a, ι a → F2}
    (hb : PTime e b) : PTime e fun a => hammingNorm (b a) := by
  have := hb.listed
  unfold _root_.hammingNorm
  ptime

@[ptime] theorem PTime.bin {b : α → ℕ} (hb : PTime e b) (hn : PTime e n) : PTime e fun a => bin (b a) (n a) := by
  unfold Pke.bin binDigit
  ptime

@[ptime] theorem PTime.num {b : α → ℕ} {x : ∀ a, Fin (b a) → F2} (hx : PTime e x) (bd : PBound e fun a => 2 ^ b a) :
    PTime e fun a => num (x a) := by
  have hb := of_listed_fin hx.listed
  have power : PBound (ext e fun a => Fin (b a)) fun p => 2 ^ p.2.val :=
    (bd.pull _ Unif.ptree_ext).two_pow_of_le fun p => p.2.2.le
  unfold Pke.num
  ptime

end Pke.Unif
