import TwoSource.Statements
import TwoSource.Time

/-!
# Theorems 7.6 and 12.2, with the paper's parameters

`twoExt_fixed` and `nmExt_fixed` ask for a threshold with a large constant, where the paper has the constant 1. The
difference disappears when the size parameter is a fixed power of the paper's `λ`.
-/

noncomputable section

namespace TwoSource

open Complexity

theorem fifteen_half_pow_le {s s' : ℕ} (gap : s + 4 ≤ s') : (15 : ℝ) * 2⁻¹ ^ s' ≤ 2⁻¹ ^ s := by
  exact_mod_cast mul_half_pow_le (N := 15) (a := 4) (b := s') (c := s) (by norm_num) (by omega)

/-- **Theorem 7.6.** -/
theorem extractor_for_most_strings : ExtractorForMostStrings := by
  obtain ⟨a, n₀, ha, power⟩ := power_suits C₂
  refine ⟨a * (c₃ + 1), n₀, fun _ _ k s => twoExt (s ^ a) (9 * k / 10), Nat.mul_pos ha c₃.succ_pos,
    PTime.polyTime (by dsimp only; ptime), fun n n' k s hn first above below hk _ X hX => ?_⟩
  rw [pow_mul] at below hk ⊢
  obtain ⟨suits, gap⟩ := power n n' s hn first above ((Nat.le_self_pow c₃.succ_ne_zero _).trans below)
  have overhead := suits.large.absorb c₃ (c₃ + 1) (by omega)
  obtain ⟨B, small, uniform⟩ := twoExt_fixed (r := 9 * k / 10) suits ((Law.isSource_id_iff.2 hX).mono (by omega))
  refine ⟨B, small.trans (Nat.pow_le_pow_right two_pos (by omega)), fun y hy => ?_⟩
  have close := Close.map ((uniform y hy).mono (fifteen_half_pow_le gap)) Prod.fst
  rwa [Law.prod_map_fst] at close

/-- **Theorem 12.2.** -/
theorem non_malleable_for_most_strings : NonMalleableForMostStrings := by
  obtain ⟨a, n₀, ha, power⟩ := power_suits C₂
  refine ⟨a * (c₄ + 1), n₀, fun _ _ r s => nmExt (s ^ a) r, Nat.mul_pos ha c₄.succ_pos,
    PTime.polyTime (by dsimp only; ptime), fun n n' k r s τ hn first above hτ below hk _ X hX => ?_⟩
  rw [pow_mul] at below hk ⊢
  obtain ⟨suits, gap⟩ := power n n' s hn first above ((Nat.le_self_pow c₄.succ_ne_zero _).trans below)
  have overhead := suits.large.absorb c₄ (c₄ + 1) (by omega)
  obtain ⟨B, small, uniform⟩ := nmExt_fixed (μ := X) (r := r) (X := Fin.cons Prod.fst fun j x => x.2 j) suits (by omega)
    ((Law.isSource_iff.2 hX).mono (by omega))
  refine ⟨B, small.trans (Nat.pow_le_pow_right two_pos (by omega)), fun y₀ hy₀ y => ?_⟩
  simpa only [tampered, Fin.cons_zero, Fin.cons_succ, Prod.mk.injEq] using
    (uniform y₀ hy₀ y).mono (fifteen_half_pow_le gap)

end TwoSource
