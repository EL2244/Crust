import PlainMinRank.Rules.SameLaw
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Rank
import Shared.Complexity.Definitions.Bits
import Shared.Probability.Coupling

/-! # Random parity checks of a random code are nearly uniform (for Lemma 13.2) -/

noncomputable section
namespace PlainMinRank.Scheme
open Complexity Matrix Module

variable {κ ι η J : Type} [Fintype κ] [Fintype ι] [Fintype η] [Fintype J]

/-- The products of uniform vectors with linearly independent vectors are uniform. -/
theorem law_products {H : η → ι → F2} (independent : LinearIndependent F2 H) :
    (law fun (Y : J → ι → F2) j i => H i ⬝ᵥ Y j) = unif _ := by
  classical
  have onto : Function.Surjective (of H).mulVec := rank_eq_card_height_iff_surjective.1 (independent.rank_matrix (M := of H))
  exact law_of_surjective (.mk' (fun (Y : J → ι → F2) j => of H *ᵥ Y j) fun _ _ => funext fun _ => mulVec_add _ _ _)
    onto.comp_left

/-- Independent uniform vectors that are orthogonal to all the `A k`. -/
def checks (η : Type) [Fintype η] (A : κ → ι → F2) : Law (η → ι → F2) :=
  law fun (H : η → LinearMap.ker (of A).mulVecLin) i => (H i).1

theorem le_finrank_ker (A : κ → ι → F2) :
    (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ Fintype.card κ * 2 ^ finrank F2 (LinearMap.ker (of A).mulVecLin) := by
  have nullity := (of A).mulVecLin.finrank_range_add_finrank_ker
  have rank := (LinearMap.range (of A).mulVecLin).finrank_le
  rw [finrank_fintype_fun_eq_card] at nullity rank
  rw [← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem pr_checks_dependent (A : κ → ι → F2) :
    (checks η A).pr (¬LinearIndependent F2 ·) ≤ 2 ^ (Fintype.card η + Fintype.card κ) / 2 ^ Fintype.card ι := by
  refine le_trans (Law.pr_mono (unif _) (E' := (¬LinearIndependent F2 ·)) fun H dependent independent => dependent ?_)
    ((pr_not_linearIndependent_le (K := F2) (V := LinearMap.ker (of A).mulVecLin) (ι := η)).trans ?_)
  · exact independent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  · rw [ZMod.card, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity), pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_finrank_ker A) (by positivity)

/-- Over a uniform code, no independent list of checks is likelier than it is among uniform lists. -/
theorem mass_checks_le {H : η → ι → F2} (independent : LinearIndependent F2 H) :
    ((unif (κ → ι → F2)).bind (checks η)).mass H ≤ (unif (η → ι → F2)).mass H := by
  classical
  have each (A : κ → ι → F2) : (checks η A).mass H ≤
      if (fun k i => H i ⬝ᵥ A k) = 0 then (2 ^ Fintype.card κ / 2 ^ Fintype.card ι) ^ Fintype.card η else 0 := by
    by_cases orthogonal : ∀ i, H i ∈ LinearMap.ker (of A).mulVecLin
    · rw [ite_eq_left (by ext k i; exact (dotProduct_comm _ _).trans (congrFun (orthogonal i) k))]
      have := Fintype.ofFinite (LinearMap.ker (of A).mulVecLin)
      refine (Law.mass_map_of_injective (unif _) (f := fun (H : η → LinearMap.ker (of A).mulVecLin) i => (H i).1)
        Subtype.val_injective.comp_left fun i => ⟨H i, orthogonal i⟩).trans_le ?_
      rw [mass_unif, Fintype.card_fun, card_eq_pow_finrank (K := F2), ZMod.card, Nat.cast_pow, ← _root_.one_div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using le_finrank_ker A
    · refine (Law.mass_eq_zero fun h => orthogonal ?_).trans_le (by split_ifs <;> positivity)
      obtain ⟨H, rfl⟩ := mem_support_law.1 h
      exact fun i => (H i).2
  refine ((unif _).ex_mono each).trans_eq ?_
  rw [Law.ex_ite, pr_eq_of_unif (law_products independent), mass_unif]
  simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, mul_zero, add_zero, div_pow, ← pow_mul,
    mul_comm (Fintype.card κ)]
  field_simp

/-- Random checks of a uniform code, with their products with uniform vectors, are nearly uniform. -/
theorem close_checks : Close (2 * (2 ^ (Fintype.card η + Fintype.card κ) / 2 ^ Fintype.card ι))
    (((unif (κ → ι → F2)).bind (checks η)).bind fun H => law fun Y : J → ι → F2 => (H, fun j i => H i ⬝ᵥ Y j)) (unif _) := by
  let P := (unif (κ → ι → F2)).bind (checks η)
  have rare : P.pr (¬LinearIndependent F2 ·) ≤ _ := (unif _).ex_le_const pr_checks_dependent
  have products := Close.bind_of_bad P (bad := (¬LinearIndependent F2 ·)) (ε := 0)
    (f := fun H => law fun Y : J → ι → F2 => (H, fun j i => H i ⬝ᵥ Y j)) (g := fun H => law fun T : J → η → F2 => (H, T)) le_rfl
    fun H h E => by rw [law_comp (law_products (not_not.1 h)) fun T => (H, T), sub_self, abs_zero]
  have uniform := close_of_mass_ratio (real := unif _) (ideal := P) (bad := (¬LinearIndependent F2 ·)) (ε := 0) le_rfl
    fun H _ h => by simpa only [sub_zero, one_mul] using mass_checks_le (not_not.1 h)
  rw [unif_prod]
  exact fun E => (products.trans (uniform.symm.bind_left _) E).trans (by linarith)

end PlainMinRank.Scheme
