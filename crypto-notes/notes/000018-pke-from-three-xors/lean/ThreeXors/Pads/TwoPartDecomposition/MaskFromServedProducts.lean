import ThreeXors.Pads.TwoPartDecomposition.BilinearMasks
import ThreeXors.Pads.TwoPartDecomposition.ServedMaps
import Foundations.Math.Hasse

/-! # Good products make a map exposing

An observation from the proof of Lemma 17.7. If every product of a linear form in `t` with a single bit of `u` is
`G`-good, then the bilinear map is `(G + 1)`-exposing. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open MvPolynomial Finset

/-- A map is exposing if the product of a linear form in `t` with one bit of `u` is always good: take one bit out of the
monomial. -/
theorem IsMask.of_served {I J L : Type} [Finite J] {B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)} {G : ℕ}
    (h : ∀ (ℓ : (I → F2) →ₗ[F2] F2) (p : J), Served (fun t u => B t u) G fun t u => ℓ t * u p) :
    IsMask (G + 1) B := by
  classical
  intro ℓ S hS
  obtain ⟨p, hp⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨V, hV⟩ := (h ℓ p).mono (Nat.le_sub_one_of_lt hS) (S.erase p) (card_erase_of_mem hp)
  refine ⟨V, fun t w => (hV t w).congr fun u => ?_⟩
  rw [monom, ← mul_prod_erase _ _ hp, mul_assoc]
  rfl

end Pke.NormalForm
