import QuantumEvenMansour.BadKeys.Rule

/-! # With independent adjacent keys, no key needs to be bad

A long chain over three rounds is fixed by the point `x` and two entries, and it determines two round keys. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Blocks
open Fintype (card)
variable {ρ X Key : Type} [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Key] [Nonempty Key] {t : ℕ}

omit [Fintype X] in
theorem exists_pairs_of_long {I : ℕ → Table X} (bounded : Bounded t I) (x : Point ℕ X) :
    ∃ pairs : Finset (X × X), #pairs ≤ t * t ∧ ∀ k, Long 3 I k x → (k 1, k 2) ∈ pairs := by
  obtain ⟨j, b, x⟩ := x
  by_cases inside : j < 3
  swap
  · exact ⟨∅, Nat.zero_le _, fun k long => (inside long.1).elim⟩
  obtain ⟨e, at_x, only⟩ : ∃ e, side b e = x ∧ ∀ e' ∈ I j, side b e' = x → e' = e := by
    by_cases recorded : ∃ e ∈ I j, side b e = x
    · obtain ⟨e, mem, at_x⟩ := recorded
      exact ⟨e, at_x, fun e' mem' at_x' => eq_of_side (bounded j).1 b mem' mem (at_x'.trans at_x.symm)⟩
    · exact ⟨(x, x), by simp [side], fun e' mem at_x => (recorded ⟨e', mem, at_x⟩).elim⟩
  -- In the round of `x` there is only one entry to choose from.
  let choices (i : ℕ) : Table X := if i = j then {e} else I i
  refine ⟨(choices 0 ×ˢ choices 1 ×ˢ choices 2).image fun p => (p.2.1.1 - p.1.2, p.2.2.1 - p.2.1.2),
    card_image_le.trans ?_, ?_⟩
  · have two (i i') : #(I i) * #(I i') ≤ t * t := Nat.mul_le_mul (bounded i).2 (bounded i').2
    rw [card_product, card_product]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals simp [choices, two]
  rintro k ⟨-, z, through, chain⟩
  dsimp only at through chain
  have chosen (i) (hi : i < 3) : ∃ c ∈ choices i, (i ≠ 0 → c.1 = z i + k i) ∧ (i ≠ 2 → c.2 = z (i + 1)) := by
    obtain mem | ⟨rfl, outer⟩ := chain i hi
    · refine ⟨(z i + k i, z (i + 1)), ?_, fun _ => rfl, fun _ => rfl⟩
      by_cases here : i = j
      · subst here
        simpa [choices] using only _ mem through
      · simpa [choices, here] using mem
    refine ⟨e, by simp [choices], ?_⟩
    cases b
    · exact ⟨fun _ => at_x.trans through.symm, fun h => by simp at outer; omega⟩
    · exact ⟨fun h => (h (by simpa using outer)).elim, fun _ => at_x.trans through.symm⟩
  obtain ⟨c₀, mem₀, -, out₀⟩ := chosen 0 (by norm_num)
  obtain ⟨c₁, mem₁, in₁, out₁⟩ := chosen 1 (by norm_num)
  obtain ⟨c₂, mem₂, in₂, -⟩ := chosen 2 (by norm_num)
  refine mem_image.2 ⟨(c₀, c₁, c₂), mem_product.2 ⟨mem₀, mem_product.2 ⟨mem₁, mem₂⟩⟩, ?_⟩
  simp [out₀ (by norm_num), in₁ (by norm_num), out₁ (by norm_num), in₂ (by norm_num)]

/-- Proposition 11.3 for one interval of three rounds. -/
theorem isBadRule_three (round : ℕ → ρ) {k : Key → ℕ → X} (few : Few X t)
    (uniform : (law fun K => (k K 1, k K 2)) = unif (X × X)) : IsBadRule 3 round k t (1 / card X) fun _ _ => False := by
  have pos : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun _ => id, fun _ => id, fun I bounded x => ?_, fun _ => 0, fun _ => le_rfl, monotone_const,
    fun _ _ _ _ => by simp [overAnswers], fun _ _ _ _ => by simp⟩
  obtain ⟨pairs, size, covers⟩ := exists_pairs_of_long (I := fun i => I (round i)) (fun i => bounded _) x
  have small : (#pairs : ℝ) ≤ card X := Nat.cast_le.2 (size.trans (le_trans (by nlinarith) few))
  calc _ ≤ (law fun K => (k K 1, k K 2)).pr (· ∈ pairs) := by
        rw [pr_law]
        exact Law.pr_mono _ fun K h => covers _ h.2
    _ ≤ _ := by
        rw [uniform, pr_unif_mem, Fintype.card_prod, Nat.cast_mul, ← div_div]
        exact div_le_div_of_nonneg_right ((div_le_one pos).2 small) pos.le

end QuantumEvenMansour.BadKeys
