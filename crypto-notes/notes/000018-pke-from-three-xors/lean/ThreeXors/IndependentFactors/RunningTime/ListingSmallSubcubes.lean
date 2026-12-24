import ThreeXors.Background.Arithmetic.SizeOfSubcubes
import Foundations.PolyTime.Calculus.Algebra
import Foundations.PolyTime.Search.Few

/-! # Listing a subcube of constant dimension

The binary vectors supported in a set of constant size can be listed in polynomial time. This is used to list all
juntas. -/

open scoped Classical

noncomputable section

namespace Pke.Unif

open Finset Pke.Obf

variable {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- The vectors supported in `U` are the indicators of its subsets, so they are computable if `U` has constant size. -/
theorem PTime.cube {U : ∀ a, Finset (X a)} (points : Listed e X) (h : PTime e U) {k : ℕ} (le : ∀ a, #(U a) ≤ k) :
    PTime e fun a => cube (U a) := by
  have few : UFew e fun a (b : X a → F2) => ∃ s ⊆ U a, b = fun v => if v ∈ s then 1 else 0 :=
    (UFew.subsets_const h le).ex (.eq (by ptime))
  refine few.ptime_finset fun a b => mem_cube.trans
    ⟨fun hb => ⟨Finset.univ.filter (b · = 1), fun v hv => ?_, funext fun v => ?_⟩, ?_⟩
  · by_contra hU
    simp [hb v hU] at hv
  · by_cases hv : b v = 1
    · simp [hv]
    · simp [F2.ne_one_iff.1 hv]
  · rintro ⟨s, hs, rfl⟩ v hv
    exact ite_eq_right fun h => hv (hs h)

end Pke.Unif
