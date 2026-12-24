import OptimalRounds.Definitions
import Shared.Algebra.Fields.Defs

/-!
# MDS matrices exist

Take `2 a` distinct elements of the field of the words. The matrix sends the values of a polynomial of degree below `a`
at the first `a` of them to its values at the others. Any `a` of these `2 a` values determine the polynomial.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Finset Function AESIndependence

variable {a b : ℕ}

theorem exists_mds_over_field (F : Type) [Field F] [Fintype F] (room : 2 * a ≤ Fintype.card F) :
    ∃ M : (Fin a → F) ≃+ (Fin a → F), IsMDS M := by
  classical
  obtain ⟨point⟩ : Nonempty (Fin a ⊕ Fin a ↪ F) := Embedding.nonempty_of_card_le (by simpa [two_mul] using room)
  have distinct : Set.InjOn (fun j => point (.inl j)) (univ : Finset (Fin a)) :=
    fun _ _ _ _ h => Sum.inl_injective (point.injective h)
  let curve := Lagrange.interpolate univ fun j => point (.inl j)
  have through (v j) : (curve v).eval (point (.inl j)) = v j :=
    Lagrange.eval_interpolate_at_node v distinct (mem_univ j)
  let M : (Fin a → F) →+ (Fin a → F) := .mk' (fun v i => (curve v).eval (point (.inr i))) fun v w => by
    funext i
    rw [map_add, Polynomial.eval_add]
    rfl
  have mds (I J : Finset (Fin a)) (square : #I = #J) (v) (hJ : ∀ j ∉ J, v j = 0) (hI : ∀ i ∈ I, M v i = 0) : v = 0 := by
    have zero : curve v = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (Jᶜ.disjSum I) point.injective.injOn ?_ ?_
      · rw [card_disjSum, square, card_compl_add_card, ← card_univ]
        exact Lagrange.degree_interpolate_lt v distinct
      · rintro (j | i) mem
        exacts [(through v j).trans (hJ j (by simpa using mem)), hI i (by simpa using mem)]
    exact funext fun j => by rw [← through v j, zero, Polynomial.eval_zero]; rfl
  have injective : Injective M := (injective_iff_map_eq_zero M).2 fun v zero =>
    mds univ univ rfl v (by simp) fun i _ => congrFun zero i
  exact ⟨.ofBijective M injective.bijective_of_finite, mds⟩

/-- The words of `b ≥ 1` bits are the additive group of a field. -/
def fieldWords (hb : b ≠ 0) : GaloisField 2 b ≃+ Word b :=
  (Module.finBasisOfFinrankEq (ZMod 2) _ (GaloisField.finrank 2 hb)).equivFun.toAddEquiv

theorem exists_mds (room : 2 * a ≤ 2 ^ b) : ∃ M : (Fin a → Word b) ≃+ (Fin a → Word b), IsMDS M := by
  obtain rfl | hb := eq_or_ne b 0
  · exact ⟨.refl _, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨M, mds⟩ := exists_mds_over_field (a := a) (GaloisField 2 b) (by rwa [GaloisField.fintype_card 2 b hb])
  have bits := fieldWords hb
  let column : (Fin a → GaloisField 2 b) ≃+ (Fin a → Word b) := .piCongrRight fun _ => bits
  refine ⟨column.symm.trans (M.trans column), fun I J square v hJ hI => column.symm.map_eq_zero_iff.1 ?_⟩
  exact mds I J square _ (fun j hj => bits.symm.map_eq_zero_iff.2 (hJ j hj))
    fun i hi => bits.map_eq_zero_iff.1 (hI i hi)

end OptimalRounds.Sparse
