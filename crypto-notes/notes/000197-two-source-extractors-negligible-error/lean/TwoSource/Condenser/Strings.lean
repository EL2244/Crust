import TwoSource.Condenser.Elections
import Shared.Complexity.Bits.Binary

/-!
# Labels as bit strings, and bit strings as labels
-/

noncomputable section

namespace TwoSource.Condenser

open Complexity Elections

variable {q r g n ℓ N : ℕ}

/-- A label of `r` field elements, with `g` bits for each. -/
def labelBits (r g : ℕ) (z : List (ZMod q)) : BitString (r * g) := fun i => binDigit (z.getD (i / g) 0).val (i % g)

/-- A number and a label of one field element, as one string of `g` bits. -/
def adviceBits (g k : ℕ) (z : List (ZMod q)) : BitString g := bin g (k * q + (z.getD 0 0).val)

/-- A bit string as a label, padded with zeros to the length `ℓ`. -/
def rootLabel (q ℓ : ℕ) (y : BitString n) : List (ZMod q) :=
  (List.ofFn fun i => if y i = 1 then 1 else 0) ++ List.replicate (ℓ - n) 0

theorem labelBits_injective [NeZero q] (fits : q ≤ 2 ^ g) {z z' : List (ZMod q)} (hz : z.length = r)
    (hz' : z'.length = r) (same : labelBits r g z = labelBits r g z') : z = z' := by
  refine List.ext_getElem (hz.trans hz'.symm) fun k hk hk' => ZMod.val_injective q ?_
  refine bin_injOn ((ZMod.val_lt _).trans_le fits) ((ZMod.val_lt _).trans_le fits) (funext fun i => ?_)
  have digit := congrFun same ⟨k * g + i, child_lt (hz ▸ hk) i.2⟩
  simp only [labelBits, child_div i.2, Nat.mul_add_mod_of_lt i.2] at digit
  simpa [bin, hk, hk'] using digit

theorem adviceBits_injective [NeZero q] (fits : N * q ≤ 2 ^ g) {k k' : ℕ} (hk : k < N) (hk' : k' < N)
    {z z' : List (ZMod q)} (hz : z.length = 1) (hz' : z'.length = 1) (same : adviceBits g k z = adviceBits g k' z') :
    k = k' ∧ z = z' := by
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hz
  obtain ⟨c', rfl⟩ := List.length_eq_one_iff.1 hz'
  have number : k * q + c.val = k' * q + c'.val :=
    bin_injOn ((child_lt hk c.val_lt).trans_le fits) ((child_lt hk' c'.val_lt).trans_le fits) same
  obtain rfl : k = k' := by simpa only [child_div (ZMod.val_lt _)] using congrArg (· / q) number
  exact ⟨rfl, by rw [ZMod.val_injective q (Nat.add_left_cancel number)]⟩

theorem length_rootLabel (fits : n ≤ ℓ) (y : BitString n) : (rootLabel q ℓ y).length = ℓ := by
  simp [rootLabel, Nat.add_sub_cancel' fits]

theorem rootLabel_injective [Fact q.Prime] : Function.Injective (rootLabel q ℓ : BitString n → _) := by
  intro y y' same
  funext i
  have bit : ∀ b b' : ZMod 2, b ≠ 1 → b' ≠ 1 → b = b' := by decide
  have entry := congrFun (List.ofFn_injective (List.append_cancel_right same)) i
  by_cases h : y i = 1 <;> by_cases h' : y' i = 1 <;> simp [h, h'] at entry ⊢
  exact bit _ _ h h'

end TwoSource.Condenser
