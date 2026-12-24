import SearchToDecision.Analysis.Mean
import Shared.LinearAlgebra.Rank
import Shared.LinearAlgebra.Blocks

/-!
# Matrices with independent columns

Any two of them, of the same shape, differ by an invertible row operation.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F E ρ : Type} [Field F] [Fintype E] [Fintype ρ] [DecidableEq ρ]

/-- The map `P x ↦ P' x` between the two column spaces extends to the whole space. -/
theorem exists_unit_mul_eq {P P' : Matrix ρ E F} (full : P.rank = card E) (full' : P'.rank = card E) :
    ∃ S : Matrix ρ ρ F, IsUnit S ∧ S * P = P' := by
  let e := LinearEquiv.ofInjective P.mulVecLin (rank_eq_card_width_iff_injective.1 full)
  let e' := LinearEquiv.ofInjective P'.mulVecLin (rank_eq_card_width_iff_injective.1 full')
  obtain ⟨g, agrees⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans e')
  refine ⟨LinearMap.toMatrix' g, LinearMap.isUnit_toMatrix'_iff.2 ((Module.End.isUnit_iff _).2 g.bijective), ?_⟩
  exact ext_iff_mulVec.2 fun x => by simpa [← mulVec_mulVec] using! (agrees (e x)).symm

/-- An invertible row operation moves the columns of `D'` into the column space of any matrix of at least the same rank. -/
theorem exists_unit_mul_eq_mul {E' : Type} [Fintype E'] {D : Matrix ρ E F} {D' : Matrix ρ E' F} (le : D'.rank ≤ D.rank) :
    ∃ (S : Matrix ρ ρ F) (W : Matrix E E' F), IsUnit S ∧ S * D' = D * W := by
  classical
  obtain ⟨r, rank⟩ : ∃ r, D'.rank = r := ⟨_, rfl⟩
  obtain ⟨c, chosen⟩ := exists_cols_rank_eq (rank.ge.trans le)
  obtain ⟨B, C, rfl, full, -⟩ := exists_rank_factorization rank
  obtain ⟨S, hS, moves⟩ := exists_unit_mul_eq (full.trans (Fintype.card_fin r).symm) (chosen.trans (Fintype.card_fin r).symm)
  have select : D * (1 : Matrix E E F).submatrix id c = D.submatrix id c := mul_submatrix_one (.refl E) c D
  exact ⟨S, (1 : Matrix E E F).submatrix id c * C, hS, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, moves, select]⟩

omit [DecidableEq ρ] in
/-- If the columns of `D` are independent and `Ξ` is uniform, then so is `Ξ D`. -/
theorem mean_mul_independent [Finite F] {κ : Type} [Finite κ] {D : Matrix ρ E F} (full : D.rank = card E) (f : Matrix κ E F → ℝ) :
    𝔼 Ξ : Matrix κ ρ F, f (Ξ * D) = 𝔼 W, f W := by
  classical
  obtain ⟨L, left⟩ := rank_eq_card_width_iff_exists_left_inverse.1 full
  exact mean_surjective (fun Ξ : Matrix κ ρ F => Ξ * D) (fun _ _ => Matrix.add_mul ..)
    (fun W => ⟨W * L, by simp only [Matrix.mul_assoc, left, Matrix.mul_one]⟩) f

omit [DecidableEq ρ] in
theorem pr_mul_independent [Finite F] {κ : Type} [Finite κ] {D : Matrix ρ E F} (full : D.rank = card E) (W : Matrix κ E F) :
    ℙ[Ξ : Matrix κ ρ F, Ξ * D = W] = 1 / Nat.card (Matrix κ E F) := by
  classical
  rw [← mass_unif' W, Law.mass_def, Law.pr_eq, Law.pr_eq]
  exact mean_mul_independent full fun W' => if W' = W then 1 else 0

end SearchToDecision
