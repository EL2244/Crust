import Mathlib

/-!
# Kraft's inequality for bits that are sent one after another

Mathlib's inequality of Kraft and McMillan is about code words. Here there are only lengths, which are real numbers.
-/

namespace FiveNGates

open Finset

variable {Ω β ι : Type} [DecidableEq β]

/-- The bit `e` is sent in a code with the lengths `ℓ e t 0` and `ℓ e t 1`, which depend only on the bits sent before
it. Then messages of total length at most `m` can tell at most `2 ^ m` things apart. -/
theorem card_image_le_of_kraft (view : Ω → β) (time : ι → ℕ) (bit : ι → Ω → ZMod 2) (ℓ : ι → Ω → ZMod 2 → ℝ)
    (kraft : ∀ e t, (2 : ℝ) ^ (-ℓ e t 0) + 2 ^ (-ℓ e t 1) ≤ 1) (E : Finset ι) {S : Finset Ω} {m : ℝ}
    (adaptive : ∀ e ∈ E, ∀ t ∈ S, ∀ t' ∈ S, (∀ d ∈ E, time d < time e → bit d t' = bit d t) → ℓ e t' = ℓ e t)
    (determines : ∀ t ∈ S, ∀ t' ∈ S, (∀ e ∈ E, bit e t' = bit e t) → view t' = view t)
    (short : ∀ t ∈ S, ∑ e ∈ E, ℓ e t (bit e t) ≤ m) : #(S.image view) ≤ (2 : ℝ) ^ m := by
  classical
  induction E using induction_on_min_value time generalizing S m with
  | empty =>
    obtain rfl | ⟨t₀, h₀⟩ := S.eq_empty_or_nonempty
    · simpa using Real.rpow_nonneg zero_le_two m
    have one : S.image view ⊆ {view t₀} :=
      image_subset_iff.2 fun t ht => mem_singleton.2 (determines t₀ h₀ t ht (by simp))
    exact le_trans (by exact_mod_cast card_le_card one) (Real.one_le_rpow one_le_two (by simpa using short t₀ h₀))
  | insert e E new first ih =>
    obtain rfl | ⟨t₀, h₀⟩ := S.eq_empty_or_nonempty
    · simpa using Real.rpow_nonneg zero_le_two m
    -- Split by the first bit, whose code is the same throughout `S`.
    have fixed (t) (ht : t ∈ S) : ℓ e t = ℓ e t₀ :=
      adaptive e (mem_insert_self e E) t₀ h₀ t ht (by grind only [mem_insert])
    have half (b : ZMod 2) : #({t ∈ S | bit e t = b}.image view) ≤ (2 : ℝ) ^ m * 2 ^ (-ℓ e t₀ b) := by
      rw [← Real.rpow_add two_pos]
      refine ih ?_ ?_ ?_ <;> simp only [mem_filter]
      · exact fun d hd t ht t' ht' same =>
          adaptive d (mem_insert_of_mem hd) t ht.1 t' ht'.1 (by grind only [mem_insert])
      · exact fun t ht t' ht' same => determines t ht.1 t' ht'.1 (by grind only [mem_insert])
      · intro t ht
        have := short t ht.1
        rw [sum_insert new, fixed t ht.1, ht.2] at this
        linarith
    have split : S = {t ∈ S | bit e t = 0} ∪ {t ∈ S | bit e t = 1} := by
      rw [← filter_or, filter_true_of_mem fun t _ => (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) _]
    grw [split, image_union, card_union_le, Nat.cast_add, half 0, half 1, ← mul_add, kraft, mul_one]

end FiveNGates
