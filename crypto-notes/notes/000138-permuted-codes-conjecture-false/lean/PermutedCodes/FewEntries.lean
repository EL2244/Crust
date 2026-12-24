import PermutedCodes.Statements
import Shared.Algebra.Codes.Dual
import Shared.Probability.Basic

/-!
# A few entries reveal nothing

On fewer positions than the dual distance, a code takes all values. So that many entries of uniform codewords are jointly
uniform, and relabeling and noise keep them so.
-/

noncomputable section

namespace PermutedCodes

open Finset

variable {K : Type} [Field K] {N : ℕ}

/-- The dual distance exceeds `d` if and only if the code takes all values on any `d` positions. -/
theorem lt_dualDistance_iff {C : LinearCode K (Fin N)} {d : ℕ} :
    d < dualDistance C ↔ ∀ S : Finset (Fin N), #S ≤ d → ∀ y : Fin N → K, ∃ c ∈ C, ∀ i ∈ S, c i = y i := by
  classical
  rw [← C.dual_distanceAtLeast_iff, ← Nat.cast_succ, ← LinearCode.le_minDist_iff, dualDistance]
  induction C.dual.minDist using ENat.recTopCoe with
  | top => simp
  | coe n => norm_cast

variable [Fintype K]

/-- A uniform symbol stays uniform when it is relabeled and resampled. -/
theorem unif_bind_resample (η : ℝ) (π : Equiv.Perm K) : ((unif K).bind fun a => resample η (π a)) = unif K :=
  Law.ext' fun φ => by
    simp only [resample, Law.ex_bind]
    rw [Law.ex_comm, ← (coin η).ex_const ((unif K).ex φ)]
    exact Law.ex_congr _ fun hit => by cases hit <;> simp [ex_unif_equiv π φ]

/-- The entries `S` are uniform if, in each row, the code takes all values on that many positions. -/
theorem entries_uniform {Q d : ℕ} {C : LinearCode K (Fin N)} (hd : d < dualDistance C) (η : ℝ) {ι : Type} [Fintype ι]
    {S : ι → Fin Q × Fin N} (distinct : Function.Injective S) (few : Fintype.card ι ≤ d) :
    ((permutedCode C η Q).map fun Y p => Y (S p).1 (S p).2) = unif (ι → K) := by
  classical
  suffices ∀ σ π,
      ((unif (Fin Q → C)).bind fun c => (disguise η σ π fun t => (c t).1).map fun Y p => Y (S p).1 (S p).2) = unif _ by
    show ((unif _).bind fun σ => (unif _).bind fun π =>
      (unif (Fin Q → C)).bind fun c => (disguise η σ π fun t => (c t).1).map fun Y p => Y (S p).1 (S p).2) = _
    simp only [this, Law.bind_const]
  intro σ π
  let clean : (Fin Q → C) →+ ι → K := ⟨⟨fun c p => (c (S p).1).1 (σ (S p).2), rfl⟩, fun _ _ => rfl⟩
  have onto : Function.Surjective clean := fun x => by
    choose c mem agree using fun t => lt_dualDistance_iff.1 hd (univ.image fun p => σ (S p).2) (card_image_le.trans few)
      fun i => Function.extend S x 0 (t, σ.symm i)
    exact ⟨fun t => ⟨c t, mem t⟩, funext fun p => (agree _ _ (mem_image_of_mem _ (mem_univ p))).trans
      (by simp [distinct.extend_apply])⟩
  have noisy (c : Fin Q → C) : ((disguise η σ π fun t => c t).map fun Y p => Y (S p).1 (S p).2) =
      Law.pi fun p => resample η (π (S p).2 (clean c p)) := by
    refine Eq.trans ?_ (Law.pi_map_comp (fun p : Fin Q × Fin N => resample η (π p.2 ((c p.1).1 (σ p.2)))) distinct)
    rw [Law.pi_uncurry]
    rfl
  simp only [noisy]
  rw [← law_bind clean fun x => Law.pi fun p => resample η (π (S p).2 (x p)), law_of_surjective clean onto, unif_pi,
    ← Law.pi_bind _ fun p a => resample η (π (S p).2 a)]
  simp only [unif_bind_resample]

theorem few_entries_are_uniform : FewEntriesAreUniform := fun _ _ _ _ _ _ _ η hd S few =>
  entries_uniform hd η (ι := S) Subtype.val_injective (by simpa)

end PermutedCodes
