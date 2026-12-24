import SpnFromLpn.Decoder.Correctors
import SpnFromLpn.Decoder.Layout
import SpnFromLpn.Estimates

/-!
# The decoders fit (Step 1)

The sizes are chosen in the order in which they depend on each other: a guard has `T ^ a` instructions, a window has `T ^ 2`
positions, and a corrector has `T ^ b` instructions. The programs assume that `T` binary digits can number all the
positions and instructions. This is true for large `T`, since there are only polynomially many.
-/

namespace SpnFromLpn.Decoder
open Complexity Filter Shared

variable {Γ ρ : Type} [Fintype Γ] [Fintype ρ] {L : ℕ → ℕ}

theorem polyBounded_wires (hL : PolyBounded L) : PolyBounded fun T => Nat.card (Wire Γ ρ T (L T)) := by
  have questions : PolyBounded fun T => Nat.card (Question ρ T (L T)) := by
    refine .mono ?_ fun T => (Question.exists_surjective ρ T (L T)).elim Nat.card_le_card_of_surjective
    simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]
    fun_prop
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]
  exact .mul (.add (.const _) (.mul questions (by fun_prop))) (by fun_prop)

theorem polyBounded_instructions (hL : PolyBounded L) :
    PolyBounded fun T => Nat.card (Instruction Γ ρ (Wire Γ ρ T (L T))) :=
  .mono (.mul (.const (Nat.card Γ)) (.mul (.const (Nat.card (ρ → F2))) (polyBounded_wires (Γ := Γ) (ρ := ρ) hL).succ))
    fun T => by rw [Nat.card_congr Instruction.equiv, Nat.card_prod, Nat.card_prod, Finite.card_option]

/-- For all large `T` there are programs of polynomial length, and the syndrome is no longer than a corrector. -/
theorem exists_layout [Group Γ] {τ : (ρ → F2) → Γ} (hτ : IsCut τ) : ∃ a b : ℕ, ∀ᶠ T in atTop,
    Nonempty (Layout τ T (T ^ b) (T ^ a) (T ^ 2)) ∧ Nat.card (Wire Γ ρ T (T ^ a * T ^ 2)) ≤ T ^ b := by
  obtain ⟨short, polyShort, guard⟩ := exists_guard hτ
  obtain ⟨a, ha⟩ := polyShort.exists_le_pow
  have interval : PolyBounded fun T => T ^ a * T ^ 2 := by fun_prop
  have instructions := polyBounded_instructions (Γ := Γ) (ρ := ρ) interval
  have wide : PolyBounded fun T => fanIn Γ ρ T (T ^ a * T ^ 2) := by
    refine .add ?_ instructions
    simp only [Nat.card_prod, Nat.card_fin]
    fun_prop
  obtain ⟨long, polyLong, corrector⟩ := exists_corrector hτ
  obtain ⟨b, hb⟩ := ((polyLong.comp wide).add (polyBounded_wires (Γ := Γ) (ρ := ρ) interval)).exists_le_pow
  refine ⟨a, b, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_le_two_pow fun T => T * T ^ b,
    eventually_le_two_pow fun T => T * T ^ b * (T ^ a * T ^ 2 * Nat.card ρ),
    eventually_le_two_pow _ instructions] with T two intervals coordinates instructions
  have numbered : Numbered Γ ρ T (T ^ b) (T ^ a * T ^ 2) :=
    ⟨intervals, by simpa only [Nat.card_prod, Nat.card_fin] using coordinates, instructions⟩
  choose main corrects using fun k =>
    ((corrector numbered le_rfl k).mono ((Nat.le_add_right _ _).trans (hb T two))).exists_padded hτ
  have guarded (I : Fin (T * T ^ b)) := ((guard (main (block I) (offset I)) (block I)).mono (ha T two)).exists_reading hτ
    (guarded_dependsOn τ (main (block I) (offset I)) (block I))
  choose guard guards reads using guarded
  exact ⟨⟨fun I => main (block I) (offset I), guard, numbered, by simpa only [block_place, offset_place] using corrects,
    guards, reads⟩, (Nat.le_add_left _ _).trans (hb T two)⟩

end SpnFromLpn.Decoder
