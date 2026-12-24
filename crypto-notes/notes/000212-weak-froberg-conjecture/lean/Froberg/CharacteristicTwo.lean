import Froberg.Statements
import Froberg.Background.ChangeOfRing
import Froberg.CharacteristicTwo.Operators
import Froberg.CharacteristicTwo.Removing
import Froberg.CharacteristicTwo.AddingMatrix
/-!
# Characteristic two (Section 7)

In characteristic two the forms of Rₙ have square zero, so we apply the method of Section 6 to tuples of matrices of
square zero. The derivative of such a tuple has one variable and one matrix fewer (Proposition 7.1), and another
construction gives one more of each (Proposition 7.2). The round trip imitates an operator on series that fixes the
prediction (1 + z)^n / (1 + z^d)^m, and whose weights are nonnegative when dm ≥ n.

The operators `stepDown` and `stepUp` are the right sides of the two propositions. We state these for single tuples,
and the passage to the infimum is made once, in `truncation_le_of_averaging`.
-/
noncomputable section
namespace Froberg
open Module
open PowerSeries (coeff)
universe u

namespace SquareZeroTuple
variable {F : Type*} [Field F] [CharP F 2] [Infinite F] {n m d : ℕ}

/-- **Proposition 7.1, removing a variable and a matrix.** In coefficients, (n + 1) hₑ₋₁ ≤ e h⁺ₑ + (dm + e) h⁺_{e-d}. -/
theorem exists_stepDown (hd : 1 ≤ d) (A : SquareZeroTuple F (n + 1) (m + 1) d) :
    ∃ B : SquareZeroTuple F n m d, (n + 1 : ℝ) • B.series ≼ stepDown m d A.series := by
  have size_pos := A.size_pos
  have comm (l k) := commute_act (F := F) (A.commute l k)
  have square (l) : act F (A.matrix l) * act F (A.matrix l) = 0 := by rw [← act_mul, A.mul_self, act_zero]
  obtain ⟨p, hp⟩ := exists_distinct_points F (Fin (n + 1))
  -- The derivative of the free module on which A acts is free over Rₙ, of n + 1 times the rank.
  have oldModule := isModuleModSquares_free F (n + 1) (Fin A.size)
  have newModule := (oldModule.derived hp).dropVariable (oldModule.derived_isSplit p)
  have dim (e : ℕ) :
      finrank F (derived (free (ModSquares.forms F (n + 1)) (Fin A.size)) e) = A.size * (n + 1) * n.choose e := by
    rw [finrank_polys, finrank_vectors, ModSquares.finrank_forms, Fintype.card_fin, mul_assoc,
      Nat.add_one_mul_choose_eq]
    ring
  -- On it, the combinations of neighbours are a square-zero tuple.
  obtain ⟨B, degree, commute, mul_self, smaller⟩ := newModule.exists_matrices dim (by positivity)
    (neighbours_raises A.raises) fun l j =>
      have linear (j : Fin (n + 1)) := neighbours_commute_tensorMap (d := d) (l := l)
        (fun k => commute_act (F := F) ((Commute.one_right (A.matrix k)).smul_right (ModSquares.var F j)))
      (linear _ _).add_right (linear _ _)
  refine ⟨⟨⟨_, by positivity, B, degree, fun l k => commute l k (neighbours_commute comm l k)⟩,
    fun l => mul_self l (neighbours_mul_self comm square l)⟩, .of_smul (c := A.size) (by positivity) ?_⟩
  rw [smul_smul, ← map_smul, A.size_smul_series]
  refine .trans (by simpa [CommutingTuple.series] using smaller) fun e => ?_
  simp only [coeff_stepDown hd, coeff_cokerSeries]
  exact_mod_cast cokerDim_neighbours_le A.raises comm square e

/-- **Proposition 7.2, adding a variable and a matrix.** In coefficients,
dm h⁺ₑ ≤ (dm + e) hₑ + (dm + e - n - 1) hₑ₋₁. -/
theorem exists_stepUp (hd : 1 ≤ d) (enough : n ≤ d * m) (A : SquareZeroTuple F n m d) :
    ∃ C : SquareZeroTuple F (n + 1) (m + 1) d, (d * m : ℝ) • C.series ≼ stepUp n m d A.series := by
  obtain ⟨B, modulo⟩ := A.exists_add_variable
  obtain ⟨C, bound⟩ := B.exists_add_matrix hd
  refine ⟨C, fun e => ?_⟩
  rw [PowerSeries.coeff_smul, smul_eq_mul]
  cases e with
  | zero => rw [coeff_zero_stepUp, C.coeff_zero_series fun _ => hd, A.coeff_zero_series fun _ => hd]
  | succ e =>
    have whole : coeff (e + 1) B.series ≤ coeff (e + 1) A.series + coeff e A.series :=
      (coeff_le_withVar (A := B.matrix) (d := d) B.degree 0 e).trans (add_le_add (modulo 0 _) (modulo 0 _))
    calc d * m * coeff (e + 1) C.series
        ≤ ∑ j, coeff (e + 1) (B.seriesModulo j) + (d * m - n + e : ℕ) * coeff (e + 1) B.series := bound _ _ (by omega)
      _ ≤ ∑ _j : Fin (n + 1), coeff (e + 1) A.series +
            (d * m - n + e : ℕ) * (coeff (e + 1) A.series + coeff e A.series) :=
        add_le_add (Finset.sum_le_sum fun j _ => modulo j _) (mul_le_mul_of_nonneg_left whole (Nat.cast_nonneg _))
      _ = coeff (e + 1) (stepUp n m d A.series) := by
        rw [coeff_succ_stepUp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast [Nat.cast_sub enough]
        ring

/-- The round trip: up, and then down again. -/
theorem exists_roundTrip (hd : 1 ≤ d) (enough : n ≤ d * m) (A : SquareZeroTuple F n m d) :
    ∃ C : SquareZeroTuple F n m d, (d * m * (n + 1) : ℝ) • C.series ≼ stepDown m d (stepUp n m d A.series) := by
  obtain ⟨B, up⟩ := A.exists_stepUp hd enough
  obtain ⟨C, down⟩ := B.exists_stepDown hd
  refine ⟨C, .trans ?_ (up.stepDown hd)⟩
  rw [map_smul, mul_smul (d * m : ℝ)]
  exact down.smul (by positivity)

/-- If dm ≥ n, every square-zero tuple has a series of at least the truncated prediction. -/
theorem truncation_le_series (hd : 1 ≤ d) (enough : n ≤ d * m) (A : SquareZeroTuple F n m d) :
    truncation (booleanSeries n m d) ≼ A.series :=
  truncation_le_of_averaging (H := fun B : SquareZeroTuple F n m d => B.series)
    (nonneg := fun B => B.series_nonneg)
    (start := fun B => by rw [coeff_zero_booleanSeries hd, B.coeff_zero_series fun _ => hd])
    (mixing := exists_le_both)
    (roundTrip_isAveraging hd enough) (by positivity) (roundTrip_booleanSeries hd)
    (imitate := exists_roundTrip hd enough) A

end SquareZeroTuple

/-- **Theorem 1.3.** Over an infinite extension of the field, the forms are a square-zero tuple of size one. -/
theorem boolean_bound : BooleanBound.{u} := by
  intro F _ _ n m d f hd enough hf
  obtain ⟨φ, hφ⟩ := ModSquares.exists_isSpanningHom F (AlgebraicClosure F) n
  have degree (i) := hφ.mem (hf i)
  refine .trans ?_ (hφ.hilbertSeries_le f)
  rw [← CommutingTuple.series_ofForms _ degree]
  exact (SquareZeroTuple.ofForms hd _ degree).truncation_le_series hd enough

end Froberg
