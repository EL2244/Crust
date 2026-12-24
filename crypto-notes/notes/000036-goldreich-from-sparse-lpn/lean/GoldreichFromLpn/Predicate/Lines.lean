import Mathlib

/-! # Lines in a grid

Sets of minority copies, any two of which share at most one copy. -/

namespace GoldreichFromLpn
open Finset

/-- Arrange `q p` members of `A` in a grid. Modulo the prime `p` it has a line of `q` points for each of `N` slopes and
each intercept. Two lines have at most one point in common, and none if they have the same slope. -/
theorem exists_lines {α : Type} [DecidableEq α] {A : Finset α} {p q N : ℕ} (prime : p.Prime) (hq : q ≤ p) (hN : N ≤ p)
    (large : q * p ≤ #A) : ∃ line : Fin N × ZMod p → Finset α, (∀ l, line l ⊆ A ∧ #(line l) = q) ∧
      ∀ l l', l ≠ l' → ∀ i ∈ line l, i ∈ line l' → l.1 ≠ l'.1 ∧ ∀ j ∈ line l, j ∈ line l' → j = i := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨grid⟩ : Nonempty (Fin q × ZMod p ↪ A) := Function.Embedding.nonempty_of_card_le (by simpa using large)
  have cast_injective {M : ℕ} (le : M ≤ p) {x y : Fin M} (h : (x.val : ZMod p) = y.val) : x = y :=
    Fin.ext (CharP.natCast_injOn_Iio (ZMod p) p (x.2.trans_le le) (y.2.trans_le le) h)
  let point (l : Fin N × ZMod p) (ξ : Fin q) : α := grid (ξ, l.1.val * ξ.val + l.2)
  have meet {l l' ξ ξ'} (h : point l' ξ' = point l ξ) : ξ' = ξ ∧ l'.1.val * ξ.val + l'.2 = l.1.val * ξ.val + l.2 := by
    obtain ⟨rfl, same⟩ := Prod.mk.inj (grid.injective (Subtype.ext h))
    exact ⟨rfl, same⟩
  refine ⟨fun l => univ.image (point l), fun l => ⟨image_subset_iff.2 fun ξ _ => (grid _).2, ?_⟩, ?_⟩
  · rw [card_image_of_injective _ fun _ _ h => (meet h).1, card_univ, Fintype.card_fin]
  · simp only [mem_image, mem_univ, true_and]
    rintro l l' ne _ ⟨ξ, rfl⟩ ⟨_, first⟩
    have slopes : l.1 ≠ l'.1 := fun same => ne (Prod.ext same (add_left_cancel (same ▸ (meet first).2)).symm)
    refine ⟨slopes, ?_⟩
    rintro _ ⟨ζ, rfl⟩ ⟨_, second⟩
    have : ((l.1.val : ZMod p) - l'.1.val) * (ζ.val - ξ.val) = 0 := by
      linear_combination (meet first).2 - (meet second).2
    rcases mul_eq_zero.1 this with h | h
    · exact (slopes (cast_injective hN (sub_eq_zero.1 h))).elim
    · rw [cast_injective hq (sub_eq_zero.1 h)]

end GoldreichFromLpn
