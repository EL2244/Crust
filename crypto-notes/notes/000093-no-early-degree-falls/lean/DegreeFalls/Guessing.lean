import DegreeFalls.Guessing.Asymptotic
import DegreeFalls.Guessing.Certificate
import DegreeFalls.Guessing.NoFalls

/-!
# Degree falls after guessing (Section 11)

Both theorems on MinRank have the same proof. The bilinear parts of the Kipnis–Shamir equations are uniform forms. By a
union bound, almost all forms are regular after every affordable guess: `Certificate.lean` shows this at the concrete
size, and `Asymptotic.lean` in the asymptotic range. Regularity excludes degree falls (`NoFalls.lean`).
-/

namespace DegreeFalls.MinRank
open Finset

variable {M K r : ℕ}

/-- Uniform matrices have uniform bilinear parts. -/
theorem law_bilinearParts (h : r ≤ M) : law (bilinearParts (K := K) h) = unif (Bilinears M K r) :=
  law_of_surjective { toFun := bilinearParts h, map_zero' := rfl, map_add' := fun _ _ => rfl } fun f =>
    ⟨fun x => .of fun i c => if hc : c.val < r then f i (x, ⟨c, hc⟩) else 0,
      funext fun _ => funext fun p => dite_eq_left p.2.isLt⟩

/-- A consequence of a property of the bilinear parts fails no more often than that property does for uniform forms. -/
theorem pr_not_le_of_bilinearParts (h : r ≤ M) {P : Bilinears M K r → Prop}
    {Q : (Fin K → Matrix (Fin M) (Fin M) 𝔽₂) → Prop} (implies : ∀ T, P (bilinearParts h T) → Q T) :
    (unif _).pr (fun T => ¬ Q T) ≤ (unif _).pr fun f => ¬ P f :=
  (Law.pr_mono _ fun T => mt (implies T)).trans_eq (pr_unif_comp (law_bilinearParts h) fun f => ¬ P f)

/-- **Theorem 9.2.** -/
theorem concrete_bound : ConcreteBound :=
  (pr_not_le_of_bilinearParts (by norm_num) fun _ => noCheapFall_of_withstands _ (by norm_num) (by norm_num)).trans
    pr_not_withstandsGuessing_le

/-- **Theorem 9.3.** -/
theorem asymptotic_bound : AsymptoticBound := by
  refine ⟨10 ^ 7, fun M K r pos few_matrices overdetermined low_rank => ?_⟩
  have range : InRange M K r := ⟨pos, few_matrices, overdetermined, low_rank⟩
  have rank_le : r ≤ M := by have := range.small_rank; omega
  have few_guesses : costExponent M K r < K ∧ costExponent M K r < r := by
    have := range.costExponent_le
    have := range.sizes_pos
    omega
  refine (pr_not_le_of_bilinearParts rank_le fun T regular => ⟨?_, ?_⟩).trans range.pr_not_stronglyRegular_le
  · exact noCheapFall_of_withstands rank_le few_guesses.1 few_guesses.2
      (regular.withstandsGuessing fun _ hw _ _ => range.le_topDegree_of_cheap hw)
  · exact noLowFall_of_reg rank_le fun X Y a b few low =>
      regular.reg Subset.rfl Subset.rfl few (range.le_topDegree low)

end DegreeFalls.MinRank
