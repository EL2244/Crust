import FourierGrowth.Mass.Conclusion
import FourierGrowth.Polynomials.BooleanFunctions
/-!
# Theorem 1.1

A polynomial with the values 0 and 1 is a pointwise idempotent 1 × 1 matrix, so Theorem 5.1 applies to it. The other
ways in which the introduction puts the theorem are in the folder `Polynomials`.
-/
namespace FourierGrowth
open Finset Cube

variable {K : Type} [Field K] {d : ℕ}

/-- Theorem 5.1 for R = 1. The left side is the part of the norm that lies above level zero. -/
theorem HasDegree.upper_levels_le_of_fin {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : HasDegree K f d) (hd : 2 ≤ d) :
    noisyNorm (rho d) (zeroOne f) - (unif _).ex (zeroOne f) ≤
      min ((unif _).ex (zeroOne f)) (1 - (unif _).ex (zeroOne f)) := by
  obtain ⟨q, degree, computes⟩ := hf
  let P : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin n) K) := .of fun _ _ => q
  have value (x) : valueAt P x = if f x then 1 else 0 := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    refine (computes x).symm.trans ?_
    cases h : f x <;> simp [h]
  have rank : normalizedRank P = zeroOne f := by
    funext x
    cases h : f x <;> simp [normalizedRank, zeroOne, value, h, Matrix.rank_one, Matrix.rank_zero]
  have bound := matrix_growth K n d 1 P hd (fun _ _ => degree) fun x => by cases h : f x <;> simp [value, h]
  rwa [noisyNorm_eq_levels, abs_of_nonneg (ex_zeroOne_nonneg f _), add_sub_cancel_left, Fintype.card_fin, ← rank]

variable {ι : Type} [Fintype ι] {f : (ι → Bool) → Bool}

/-- The same for any finite set of variables. -/
theorem HasDegree.upper_levels_le (hf : HasDegree K f d) (hd : 2 ≤ d) :
    noisyNorm (rho d) (zeroOne f) - (unif _).ex (zeroOne f) ≤
      min ((unif _).ex (zeroOne f)) (1 - (unif _).ex (zeroOne f)) := by
  let e := Fintype.equivFin ι
  rw [← noisyNorm_rename _ e, ← ex_unif_equiv (e.arrowCongr (Equiv.refl Bool)).symm]
  exact (hf.rename e).upper_levels_le_of_fin hd

/-- The function (-1)^f has norm at most 1, because |1 - 2a| + 2 min(a, 1 - a) = 1. -/
theorem HasDegree.noisyNorm_le_one (hf : HasDegree K f d) (hd : 2 ≤ d) : noisyNorm (rho d) (plusMinus f) ≤ 1 := by
  obtain ⟨small, large⟩ := le_min_iff.1 (hf.upper_levels_le hd)
  rw [noisyNorm_plusMinus, ← le_sub_iff_add_le, abs_le]
  constructor <;> linarith

/-- **Theorem 1.1.** -/
theorem polynomial_growth : PolynomialGrowth := fun _ _ _ d _ hd hf =>
  ⟨hf.noisyNorm_le_one hd, inv_rho d ▸ levelL1_le_of_noisyNorm_le_one (rho_pos hd) (hf.noisyNorm_le_one hd)⟩

end FourierGrowth
