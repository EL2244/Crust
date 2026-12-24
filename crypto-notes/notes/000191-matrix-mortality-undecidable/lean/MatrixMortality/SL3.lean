import MatrixMortality.Statements
import MatrixMortality.SL3.Wrappers
import MatrixMortality.SL3.Digits
import MatrixMortality.Background.Computing
import Shared.Complexity.Computability.Minsky

/-!
# The theorem on SL₃(ℤ) (Section 7)

The mistakes of a guessed computation are the digits of a number system built from a continued fraction.

1. `Group`, `Carries`: the digits cannot cancel, because a carry never dies out (Lemma 7.2).
2. `Graph`: so the machine halts if and only if some path of a finite graph has a given label (Lemma 7.4).
3. `Free`, `Wrappers`: wrappers from a free group (Lemma 7.5) make the graph unnecessary.

Here this is applied to the machine of Minsky's theorem, which empties its counters before it halts. `Digits` has the
expansion in convergents (Lemma 7.1), which the three steps do not use.
-/

namespace MatrixMortality

open Complexity SL3

/-- A machine halts on input `n` with empty counters if and only if `τ` is a product of the generators. -/
theorem SL3.halts_iff_mem (M : CounterMachine 2) (n : ℕ) :
    Reaches M n none (0, 0) ↔ target M ![6 * 2 ^ n, 0] ∈ Subsemigroup.closure (generator '' Graph M) := by
  rw [target_mem_iff]
  exact ⟨spells_of_halts, fun h => halts_of_spells h (translation_shift _)⟩

theorem SL3.computable_target (M : CounterMachine 2) :
    TuringComputable fun n : ℕ => toMatrix (target M ![6 * 2 ^ n, 0]) := by
  simp only [target, map_mul, toMatrix_shift]
  computable

/-- **Theorem 1.3.** -/
theorem specialLinearSemigroup : SpecialLinearSemigroup := by
  obtain ⟨M, undecidable, empties⟩ := exists_undecidable_counterMachine
  have reduction (n : ℕ) :
      M.Halts n ↔ toMatrix (target M ![6 * 2 ^ n, 0]) ∈ Subsemigroup.closure (toMatrix '' (generator '' Graph M)) := by
    simp only [mem_closure_hom_image, toMatrix_injective.eq_iff, exists_eq_right, ← halts_iff_mem]
    exact ⟨fun ⟨c, h⟩ => reaches_of_haltsWith (c := 0) (empties n c h ▸ h), Reaches.halts⟩
  refine ⟨toMatrix '' (generator '' Graph M), ((Set.toFinite _).image _).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨g, -, rfl⟩
    exact toMatrix_mem g
  · exact not_computablePredOn undecidable _ (computable_target M) (fun _ => toMatrix_mem _) reduction
  · exact not_computablePredOn undecidable _ (computable_target M) (fun _ => (toMatrix_mem _).1) reduction

end MatrixMortality
