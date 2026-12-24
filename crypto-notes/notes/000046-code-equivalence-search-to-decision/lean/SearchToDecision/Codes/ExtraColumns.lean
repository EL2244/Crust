import SearchToDecision.Codes.Monomial
import Shared.LinearAlgebra.Blocks

/-!
# Extra columns that are guessed

A longer code has the columns `E ⊕ ι`. A monomial map that fixes the extra columns `E` is a monomial map of the old columns `ι`.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F E ρ ι : Type} [Field F]

namespace MonomialMap

variable (E) in
/-- The monomial map that acts as `g` on the old columns and fixes the extra ones. -/
def pad (g : MonomialMap F ι) : MonomialMap F (E ⊕ ι) := ⟨Equiv.sumCongr (.refl E) g.perm, Sum.elim (fun _ => 1) g.scalar⟩

theorem exists_eq_pad [Finite E] [Finite ι] {g : MonomialMap F (E ⊕ ι)}
    (fixes : ∀ e, g.perm (.inl e) = .inl e ∧ g.scalar (.inl e) = 1) : ∃ g' : MonomialMap F ι, g = g'.pad E := by
  obtain ⟨⟨_, π⟩, split⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := g.perm)
    (Set.mapsTo_range_iff.2 fun e => ⟨e, (fixes e).1.symm⟩)
  refine ⟨⟨π, fun j => g.scalar (.inr j)⟩, MonomialMap.ext (Equiv.ext ?_) (funext ?_)⟩
  · rintro (e | j)
    exacts [(fixes e).1, Equiv.congr_fun split.symm (.inr j)]
  · rintro (e | j)
    exacts [(fixes e).2, rfl]

theorem fromCols_mul_pad [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] (g : MonomialMap F ι) (P : Matrix ρ E F)
    (Z : Matrix ρ ι F) : fromCols P Z * (g.pad E).matrix = fromCols P (Z * g.matrix) := by
  ext r c
  rw [mul_matrix_apply]
  rcases c with e | j
  exacts [mul_one _, (mul_matrix_apply g j Z r).symm]

end MonomialMap

open MonomialMap

variable [Fintype E]

variable (E) in
/-- The extra columns together with the old marked columns `B`. -/
def withExtra (B : Finset ι) : Finset (E ⊕ ι) := Finset.univ.disjSum B

theorem inl_mem_withExtra (B : Finset ι) (e : E) : .inl e ∈ withExtra E B := Finset.inl_mem_disjSum.2 (Finset.mem_univ e)

theorem card_withExtra (B : Finset ι) : (withExtra E B).card = card E + B.card := Finset.card_disjSum _ B

theorem exists_eq_pad_of_mem [Finite ι] {B : Finset ι} {g : MonomialMap F (E ⊕ ι)} (hg : g ∈ fixing F (withExtra E B)) :
    ∃ g' ∈ fixing F B, g = g'.pad E := by
  obtain ⟨g, rfl⟩ := exists_eq_pad fun e => hg _ (inl_mem_withExtra B e)
  exact ⟨g, fun j hj => (hg (.inr j) (Finset.inr_mem_disjSum.2 hj)).imp Sum.inr.inj id, rfl⟩

theorem marked_withExtra [DecidableEq E] [Fintype ι] [DecidableEq ι] {y : Matrix ρ (E ⊕ ι) F → ℝ} {B : Finset ι}
    (marked : ∀ P, Marked (fun Z => y (fromCols P Z)) B) : Marked y (withExtra E B) := by
  intro g hg W
  obtain ⟨g, fixes, rfl⟩ := exists_eq_pad_of_mem hg
  rw [← fromCols_toCols W, fromCols_mul_pad]
  exact marked _ g fixes _

end SearchToDecision
