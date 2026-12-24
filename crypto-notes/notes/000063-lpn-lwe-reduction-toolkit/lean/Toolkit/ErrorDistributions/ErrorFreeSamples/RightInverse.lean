import Toolkit.Background.Matrices.Completion
import Toolkit.Statements.ErrorDistributions
/-!
# A wide uniform matrix has a right inverse

This holds over any finite commutative ring in which units are not rare. A row that contains a unit is the first row of an
invertible matrix, and we add one such row at a time. The paper finds the same units by Gaussian elimination.
-/
namespace Toolkit.ErrorFreeSamples
noncomputable section
open Classical Law Matrix Completion
open Fintype (card)
variable {R k n N : Type} [CommRing R] [Finite R] [Fintype k] [Fintype n] [Fintype N]

theorem pr_no_unit : ((unif (n → R)).pr fun row => ∀ j, ¬ IsUnit (row j)) = nonUnits R ^ card n :=
  pr_unif_forall fun x : R => ¬ IsUnit x

variable [DecidableEq n] [DecidableEq N]

omit [Finite R] in
/-- A row with a unit in it can be put in any place `i` of an invertible matrix. The other rows are unit vectors. -/
theorem exists_invertible_with_row {row : N → R} {j : N} (unit : IsUnit (row j)) (i : N) :
    ∃ T : Matrix N N R, IsUnit T.det ∧ T i = row := by
  refine ⟨(updateRow 1 j row).submatrix (Equiv.swap i j) id, ?_, by ext; simp⟩
  rw [det_permute, ← cramer_transpose_apply, transpose_one, cramer_one]
  exact ((Equiv.Perm.sign _).isUnit.map (Int.castRingHom R)).mul unit

/-- If the first rows extend to an invertible matrix unless they are `bad`, then invertible matrices are not much rarer
in the larger dimension. -/
theorem le_invertibleFraction (ι : k ⊕ n ≃ N) {bad : Matrix k N R → Prop}
    (extend : ∀ G, ¬ bad G → ∃ T, IsUnit T.det ∧ top ι T = G) :
    (1 - (unif _).pr bad) * invertibleFraction R n ≤ invertibleFraction R N := by
  rw [← pr_not, pr, ← ex_mul_const]
  refine (ex_mono _ fun G => ?_).trans (ex_stack ι _).le
  split
  · next good =>
    obtain ⟨T, unit, rfl⟩ := extend G good
    exact (one_mul _).trans_le (pr_stack ι ⟨bot ι T, by rwa [stack_top_bot]⟩).ge
  · exact (zero_mul _).trans_le (pr_nonneg _ _)

theorem one_more_row (size : 1 + card n = card N) :
    (1 - nonUnits R ^ card N) * invertibleFraction R n ≤ invertibleFraction R N := by
  let ι : Unit ⊕ n ≃ N := Fintype.equivOfCardEq (by simpa using size)
  rw [← pr_no_unit, pr, ← ex_pi_apply (fun _ : Unit => unif (N → R)) (), ← unif_pi]
  refine le_invertibleFraction ι (bad := fun G => ∀ j, ¬ IsUnit (G () j)) fun G good => ?_
  obtain ⟨j, unit⟩ := not_forall.1 good
  obtain ⟨T, invertible, row⟩ := exists_invertible_with_row (not_not.1 unit) (ι (.inl ()))
  exact ⟨T, invertible, funext fun _ => row⟩

theorem more_rows {J : ℕ} (size : J + card n = card N) :
    (1 - J * nonUnits R ^ (card n + 1)) * invertibleFraction R n ≤ invertibleFraction R N := by
  have ν0 : 0 ≤ nonUnits R := pr_nonneg _ _
  induction J generalizing N with
  | zero =>
    simpa using le_invertibleFraction (R := R) (k := Empty) (n := n) (N := N) (Fintype.equivOfCardEq (by simpa using size))
      (bad := fun _ => False) fun G _ => ⟨1, by simp, by ext i; exact i.elim⟩
  | succ J ih =>
    have before := ih (N := Fin (J + card n)) (by simp)
    have last := one_more_row (R := R) (n := Fin (J + card n)) (N := N) (by simp; omega)
    have small : nonUnits R ^ card N ≤ nonUnits R ^ (card n + 1) := pow_le_pow_of_le_one ν0 (pr_le_one _ _) (by omega)
    have le_one : nonUnits R ^ card N ≤ 1 := pow_le_one₀ ν0 (pr_le_one _ _)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left before (sub_nonneg.2 le_one)).trans last)
    rw [← mul_assoc]; push_cast
    refine mul_le_mul_of_nonneg_right ?_ invertibleFraction_pos.le
    linarith [show 0 ≤ nonUnits R ^ card N * (J * nonUnits R ^ (card n + 1)) by positivity]

/-- A uniform `k × (k + d)` matrix has a right inverse, except with probability `k ν ^ (d + 1)`. -/
theorem pr_not_onto [DecidableEq k] {d : ℕ} (size : card k + d = card n) :
    ((unif (Matrix k n R)).pr fun X => ¬ ∃ Y : Matrix n k R, X * Y = 1) ≤ card k * nonUnits R ^ (d + 1) := by
  let ι : k ⊕ Fin d ≃ n := Fintype.equivOfCardEq (by simpa using size)
  have onto (T : Matrix n n R) (unit : IsUnit T.det) : ∃ Y : Matrix n k R, top ι T * Y = 1 :=
    ⟨(top ι T⁻¹ᵀ)ᵀ, by simpa using congrArg transpose (blocks ι unit).1⟩
  have count := more_rows (R := R) (n := Fin d) (N := n) (J := card k) (by simpa using size)
  rw [← le_div_iff₀ invertibleFraction_pos, Fintype.card_fin] at count
  refine (le_abs_self _).trans ((abs_ex_le_top ι _ fun X => by split <;> simp).trans ?_)
  rw [ex_uniformGL_congr (G := fun _ => 0), ex_const, abs_zero]
  · linarith
  · exact fun T unit => ite_eq_right (not_not.2 (onto T unit))

end
end Toolkit.ErrorFreeSamples
