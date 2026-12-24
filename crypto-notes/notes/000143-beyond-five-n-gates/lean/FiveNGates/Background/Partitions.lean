import FiveNGates.Background.Indicator

/-!
# Small parts cover little

A map `view : Ω → β` partitions `Ω` by its values. If there are few parts, then few points lie in small ones.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

variable {Ω β γ : Type} [Fintype Ω]

/-- The points that look like `t`. -/
def part (view : Ω → β) (t : Ω) : Finset Ω := {t' | view t' = view t}

@[simp] theorem mem_part {view : Ω → β} {t t' : Ω} : t' ∈ part view t ↔ view t' = view t := by
  simp [part]

/-- A set is small if its points lie in small parts, and these parts can be named by few labels. -/
theorem card_le_of_small_parts (view : Ω → β) (label : Ω → γ) {T : Finset Ω} {L : Finset γ} {K : ℝ} (hK : 0 ≤ K)
    (mem : ∀ t ∈ T, label t ∈ L) (determines : ∀ t ∈ T, ∀ t' ∈ T, label t' = label t → view t' = view t)
    (small : ∀ t ∈ T, #(part view t) ≤ K) : #T ≤ #L * K := by
  rw [card_eq_sum_card_fiberwise (f := label) (t := L) mem, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun l _ => ?_
  obtain empty | ⟨t, h⟩ := ({t ∈ T | label t = l} : Finset Ω).eq_empty_or_nonempty
  · simpa [empty] using hK
  obtain ⟨ht, rfl⟩ := mem_filter.1 h
  refine le_trans (Nat.cast_le.2 (card_le_card fun t' ht' => ?_)) (small t ht)
  exact mem_part.2 (determines t ht t' (mem_filter.1 ht').1 (mem_filter.1 ht').2)

end FiveNGates
