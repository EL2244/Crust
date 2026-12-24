import Shared.LinearAlgebra.Rank
import Shared.Probability.Basic

/-!
# Affinely independent messages have independent coincidences

The symbol of a message `x` in the position whose column is `g` is the dot product `x ⬝ᵥ g`. For a random column,
`s + 1` affinely independent messages all have the same symbol with probability exactly `q⁻ˢ`. This is the step that
fails for Reed–Solomon codes.
-/

open Finset Matrix

namespace RandomLinearCodes

variable {F ι : Type} [Field F] {k : ℕ} {x : ι → Fin k → F}

/-- The messages `x j` with `j ∈ M` all have the same symbol in the column `g`. -/
def SameSymbol (x : ι → Fin k → F) (M : Finset ι) (g : Fin k → F) : Prop := ∃ z, ∀ j ∈ M, x j ⬝ᵥ g = z

variable [Fintype F]

/-- A random vector satisfies `s` independent linear equations with probability `q⁻ˢ`. -/
theorem pr_forall_dotProduct_eq_zero [Fintype ι] (hx : LinearIndependent F x) :
    ((unif (Fin k → F)).pr fun g => ∀ j, x j ⬝ᵥ g = 0) = 1 / (Fintype.card F : ℝ) ^ Fintype.card ι := by
  classical
  have onto : Function.Surjective (of x).mulVec :=
    rank_eq_card_height_iff_surjective.1 (LinearIndependent.rank_matrix (M := of x) hx)
  have uniform := pr_eq_of_unif (law_of_surjective (of x).mulVecLin.toAddMonoidHom onto) 0
  rw [Fintype.card_fun, Nat.cast_pow] at uniform
  exact (Law.pr_congr _ fun g => funext_iff.symm).trans uniform

/-- The differences from one of the messages are linearly independent, and each must have the symbol 0. -/
theorem pr_sameSymbol (hx : AffineIndependent F x) {M : Finset ι} (hM : M.Nonempty) :
    (unif (Fin k → F)).pr (SameSymbol x M) = 1 / (Fintype.card F : ℝ) ^ (#M - 1) := by
  classical
  obtain ⟨i, hi⟩ := hM
  have differences := ((affineIndependent_iff_linearIndependent_vsub F x i).1 hx).comp
    (fun j : M.erase i => ⟨j, ne_of_mem_erase j.2⟩) fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  rw [← card_erase_of_mem hi, ← Fintype.card_coe (M.erase i), ← pr_forall_dotProduct_eq_zero differences]
  refine Law.pr_congr _ fun g => ?_
  simp only [Function.comp_apply, vsub_eq_sub, sub_dotProduct, sub_eq_zero]
  constructor
  · rintro ⟨z, hz⟩ j
    rw [hz i hi, hz j (mem_of_mem_erase j.2)]
  · refine fun h => ⟨x i ⬝ᵥ g, fun j hj => ?_⟩
    obtain rfl | hji := eq_or_ne j i
    exacts [rfl, h ⟨j, mem_erase.2 ⟨hji, hj⟩⟩]

end RandomLinearCodes
