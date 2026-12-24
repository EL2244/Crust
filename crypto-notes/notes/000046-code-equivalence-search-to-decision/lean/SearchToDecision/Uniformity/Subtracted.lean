import SearchToDecision.Uniformity.GowersNorm
import SearchToDecision.Labels.Subtraction
import SearchToDecision.Labels.RandomEquations

/-!
# Gowers norms of invariants and of subtracted codes

The local Gowers norm of an invariant is a mean of products of its values, so it is again an invariant. And if `y` is not
uniform at the subtracted code, then `gl y` is not uniform at the longer code (Lemma 11.1(v)): the steps that leave the extra
columns alone form a subgroup of small index, and they are uniform steps of the subtracted code.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype F] [Fintype E] [DecidableEq E] [Fintype ρ] [DecidableEq ρ] [Fintype ι]
  {y : Matrix ρ ι F → ℝ}

theorem RowInvariant.localGowers (hy : RowInvariant y) (m : ℕ) : RowInvariant (localGowers m y) := fun S Y unit => by
  simp only [← localGowers_unit_mul m y Y unit, hy S _ unit]

theorem Machine.Invariant.localGowers [DecidableEq ι] [Bits F] {M : Machine F} [M.Fits ρ] [M.Fits ι] {B : Finset ι} {s : ℝ}
    (hy : M.Invariant y B s) (m : ℕ) : M.Invariant (fun Y => localGowers m y Y / 16) B (4 * s + 11) := by
  have value (x : Matrix ρ (Fin m) F × Matrix (Fin m) ι F) := (hy.estimates.translate (x.1 * x.2)).half_sub (hy.T m).estimates
  have inner (z z') := Estimates.ex (unif _) fun x => (value (x + z)).mul (value (x + z'))
  have outer := Estimates.ex (unif _) fun z => .ex (unif _) fun z' => (inner z z').mul (inner z z')
  refine ⟨(outer.mono (by linarith)).congr fun Y => ?_, fun S Y unit => by simp only [hy.rows.localGowers m S Y unit],
    fun g fixes Y => by simp only [← localGowers_mul_unit m y Y g.isUnit_matrix, hy.marked g fixes]⟩
  simp only [SearchToDecision.localGowers, gowers, sq, div_mul_div_comm, Law.ex_div_const]
  norm_num only

omit [DecidableEq E] [DecidableEq ρ] in
/-- The steps that leave the columns `E` alone form a subgroup of index `q^(m |E|)`. -/
theorem gowers_fixed_columns_le (m : ℕ) (φ : Matrix ρ (Fin m) F × Matrix (Fin m) (E ⊕ ι) F → ℝ) :
    (gowers fun x : Matrix ρ (Fin m) F × Matrix (Fin m) ι F => φ (x.1, fromCols 0 x.2)) ≤
      (card F ^ (m * card E) : ℕ) ^ 4 * gowers φ := by
  refine gowers_injective_le φ _ (fun x z => ?_) (fun x z same => ?_) ?_
  · simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, fromCols_add, add_zero]
  · rw [Prod.mk.injEq, fromCols_ext_iff] at same
    exact Prod.ext same.1 same.2.2
  · simp only [Nat.card_prod, natCard_matrix, Fintype.card_sum, Fintype.card_fin]
    ring

omit [Fintype F] [Fintype ι] in
/-- Such a step is a step of the subtracted code. -/
theorem subtracted_add_step (hy : RowInvariant y) {S : Matrix (E ⊕ ρ) (E ⊕ ρ) F} {W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F}
    (reduces : RowReduces S (constraint 1 W)) {m : ℕ} (D : Matrix (E ⊕ ρ) (Fin m) F) (B : Matrix (Fin m) ι F) :
    subtracted E y (W + D * fromCols (0 : Matrix (Fin m) (E ⊕ E) F) B) = y ((S * W.toCols₂).toRows₂ + (S * D).toRows₂ * B) := by
  rw [subtracted, onSubcode, constraint_add, constraint_mul, ← fromCols_zero, constraint_fromCols, Matrix.zero_mul, sub_self,
    Matrix.mul_zero, add_zero, shortened_eq hy reduces]
  change y (S * (W.toCols₂ + D * B)).toRows₂ = _
  rw [Matrix.mul_add, ← Matrix.mul_assoc]
  rfl

/-- **Lemma 11.1(v).** -/
theorem subtracted_localGowers_le (hy : RowInvariant y) (m : ℕ) (W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F) :
    subtracted E (localGowers m y) W ≤ (card F ^ (m * card (E ⊕ E)) : ℕ) ^ 4 * localGowers m (subtracted E y) W := by
  rcases ne_or_eq (constraint 1 W).rank (card E) with dependent | full
  · exact (onSubcode_of_rank_ne _ dependent).trans_le (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (gowers_nonneg _))
  obtain ⟨S, reduces⟩ := exists_rowReduces_iff.2 full
  obtain ⟨U, inverse⟩ := reduces.1.exists_right_inv
  let Y : Matrix ρ ι F := (S * W.toCols₂).toRows₂
  let c := T m (subtracted E y) W
  calc subtracted E (localGowers m y) W
      = localGowers m y Y := shortened_eq (hy.localGowers m) reduces _
    _ ≤ gowers fun x : Matrix ρ (Fin m) F × Matrix (Fin m) ι F => y (Y + x.1 * x.2) - c := by
        refine (gowers_le_add_const _ ?_ (T m y Y - c)).trans_eq (by simp only [sub_add_sub_cancel])
        rw [Law.ex_sub, Law.ex_const, ex_unif_pair]
        exact sub_self _
    _ = gowers fun x : Matrix (E ⊕ ρ) (Fin m) F × Matrix (Fin m) ι F =>
          subtracted E y (W + x.1 * fromCols (0 : Matrix (Fin m) (E ⊕ E) F) x.2) - c := by
        rw [← gowers_surjective _ (fun x : Matrix (E ⊕ ρ) (Fin m) F × Matrix (Fin m) ι F => ((S * x.1).toRows₂, x.2))
          (fun x z => Prod.ext (congrArg toRows₂ (Matrix.mul_add S x.1 z.1)) rfl)
          fun x => ⟨(U * fromRows 0 x.1, x.2), by simp [← Matrix.mul_assoc, inverse]⟩]
        simp only [subtracted_add_step hy reduces, Y]
    _ ≤ _ := gowers_fixed_columns_le m fun x : Matrix (E ⊕ ρ) (Fin m) F × Matrix (Fin m) ((E ⊕ E) ⊕ ι) F =>
        subtracted E y (W + x.1 * x.2) - c

end SearchToDecision
