import Mathlib

/-!
# Example 3.1: why one key matters

The scheme has two coins, which we read as an element of the field with four elements, and it fails when both are 0. There
are sixteen copies `(u, v)`, the public table is `G(u, v) = u v`, and the keys are the maps that are affine modulo 2.

The paper bounds the failures by correlations. Here they are counted directly.
-/

namespace PerfectCorrectness.AffineExample

/-- The field with four elements. -/
abbrev F4 : Type := GaloisField 2 2

/-- Copy `i` fails with the key `F`. -/
def Fails (F : F4 × F4 →ᵃ[ZMod 2] F4) (i : F4 × F4) : Prop := F i + i.1 * i.2 = 0

/-- With a separate key for each copy, all sixteen can fail. -/
theorem all_can_fail (i : F4 × F4) : ∃ F, Fails F i := ⟨.const _ _ (-(i.1 * i.2)), neg_add_cancel _⟩

/-- With one key, at most seven do. Set aside one failure in each of the four rows `u`. Any other failure is determined by its
offset from the one in its row, and there are three nonzero offsets. -/
theorem at_most_seven_fail (F : F4 × F4 →ᵃ[ZMod 2] F4) : Nat.card {i // Fails F i} ≤ 7 := by
  classical
  choose! first fails using fun u (h : ∃ v, Fails F (u, v)) => h
  have offset {u v : F4} (h : Fails F (u, v)) : u * (v - first u) = -F.linear (0, v - first u) := by
    have affine : F.linear (0, v - first u) = F (u, v) - F (u, first u) := by simpa using F.linearMap_vsub (u, v) (u, first u)
    have h' := fails u ⟨v, h⟩
    unfold Fails at h h'
    linear_combination h - h' + affine
  let name (i : {i // Fails F i}) : F4 ⊕ F4ˣ := if h : i.1.2 - first i.1.1 = 0 then .inl i.1.1 else .inr (.mk0 _ h)
  have distinct : Function.Injective name := by
    rintro ⟨⟨u, v⟩, h⟩ ⟨⟨u', v'⟩, h'⟩ same
    have := offset h
    have := offset h'
    simp only [name] at same
    split_ifs at same <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Units.mk0_inj] at same <;> grind
  simpa [Nat.card_units, GaloisField.card] using Nat.card_le_card_of_injective name distinct

end PerfectCorrectness.AffineExample
