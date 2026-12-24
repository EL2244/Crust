import Shared.Algebra.Codes.PolishchukSpielman
import Shared.Algebra.Codes.ReedSolomon
import TestableCodes.Robust.Arrays

/-!
# The error-locator polynomial (Lemma A.1, Step 1)

Let one array have columns of low degree, let another have rows of low degree, and let the two rarely differ. Some
polynomial `E` of low degree vanishes wherever they do. After multiplication by `E` they become one array, of low degree
in both directions. By the lemma of Polishchuk and Spielman, which the shared library proves, it can be divided by `E`.

The paper takes the degree of `E` as small as the number of differences allows. We take a tenth of the side of the
array, which is small enough.
-/

noncomputable section

namespace TestableCodes.Robust
open Finset Function LinearCode Polynomial Polynomial.Bivariate

variable {H K : Type} [Field K] {α β : H → K} {d k : ℕ} {E M P : K[X][X]} {f f₁ f₂ : H → H → K}

/-! ## Polynomials in two variables as arrays -/

/-- The array of the values of `P` at the points `(α x, β y)`. -/
def values (α β : H → K) (P : K[X][X]) (x y : H) : K := P.evalEval (α x) (β y)

theorem values_eq (x y : H) : values α β P x y = (atX (α x) P).eval (β y) := (eval_atX ..).symm

theorem values_swap (x y : H) : values β α (swap P) y x = values α β P x y := by
  rw [values_eq, values_eq, eval_atX_swap]

/-- `P` has degree at most `d` in each variable. -/
def DegreesLE (P : K[X][X]) (d : ℕ) : Prop := (swap P).natDegree ≤ d ∧ P.natDegree ≤ d

theorem DegreesLE.inTensorCode (hP : DegreesLE P d) (α β : H → K) :
    InTensorCode (reedSolomon α (d + 1)) (reedSolomon β (d + 1)) (values α β P) where
  column _ := mem_reedSolomon_succ.2
    ⟨_, (natDegree_atX_le _ _).trans hP.1, _root_.funext fun _ => by rw [← values_swap, values_eq]⟩
  row _ := mem_reedSolomon_succ.2 ⟨_, (natDegree_atX_le _ _).trans hP.2, _root_.funext (values_eq _)⟩

/-- Lagrange's formula gives a word of degree at most `d` in terms of any `d + 1` of its symbols. -/
theorem eq_sum_basis [DecidableEq H] (hα : Injective α) {T : Finset H} (enough : d < #T) {c : H → K}
    (hc : c ∈ reedSolomon α (d + 1)) (x : H) : c x = ∑ t ∈ T, c t * (Lagrange.basis T α t).eval (α x) := by
  obtain ⟨p, degree, rfl⟩ := mem_reedSolomon.1 (reedSolomon_mono enough hc)
  simpa [eval_finsetSum] using congrArg (Polynomial.eval (α x)) (Lagrange.eq_interpolate hα.injOn degree)

theorem mul_mem_of_degrees {c c' : H → K} (hc : c ∈ reedSolomon α (k + 1)) (hc' : c' ∈ reedSolomon α (d + 1)) :
    (fun x => c x * c' x) ∈ reedSolomon α (k + d + 1) :=
  mul_mem_reedSolomon (k := k) (l := d + 1) hc hc'

variable [Fintype H]

/-- An array of low degree on every column and every row is a polynomial of low degree in each variable. -/
theorem exists_values_eq (hα : Injective α) (room : d < Fintype.card H)
    (hf : InTensorCode (reedSolomon α (d + 1)) (reedSolomon β (d + 1)) f) :
    ∃ M, DegreesLE M d ∧ ∀ x y, values α β M x y = f x y := by
  classical
  -- Interpolate between d + 1 of the rows.
  obtain ⟨T, -, size⟩ := exists_subset_card_eq (s := (univ : Finset H)) (n := d + 1) room
  choose row degree hrow using fun x => mem_reedSolomon_succ.1 (hf.row x)
  refine ⟨∑ t ∈ T, (row t).map C * C (Lagrange.basis T α t), ⟨?_, ?_⟩, fun x y => ?_⟩
  · simp only [map_sum, map_mul, swap_map_C, swap_C]
    refine natDegree_sum_le_of_forall_le _ _ fun t ht => (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_map_le.trans (by rw [Lagrange.natDegree_basis hα.injOn ht]; omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun t _ =>
      (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (degree t))
  · rw [eq_sum_basis hα (T := T) (by omega) (hf.column y) x, values, evalEval_finsetSum]
    simp only [evalEval_mul, evalEval_map_C, evalEval_C, hrow]

/-- On one row, an identity between values is an identity between polynomials. -/
theorem atX_eq_mul (hβ : Injective β) (room : k + d < Fintype.card H) {x : H} {Q : K[X]} (hM : M.natDegree ≤ k + d)
    (hE : E.natDegree ≤ k) (hQ : Q.natDegree ≤ d) (same : ∀ y, values α β M x y = values α β E x y * Q.eval (β y)) :
    atX (α x) M = atX (α x) E * Q :=
  eq_of_natDegree_lt_card_of_eval_eq _ _ hβ (fun y => by simpa [values_eq] using same y) <| room.trans_le' <|
    max_le ((natDegree_atX_le _ _).trans hM) (natDegree_mul_le_of_le ((natDegree_atX_le _ _).trans hE) hQ)

/-! ## Multiplying and dividing by the error locator -/

variable [Nonempty H]

/-- There are more monomials than differences, so some nonzero `E` has `E f₁ = E f₂`. -/
theorem exists_error_locator (α β : H → K) (close : entryDist f₁ f₂ ≤ 1 / 128) :
    ∃ E ≠ 0, DegreesLE E (Fintype.card H / 10) ∧ ∀ x y, values α β E x y * f₁ x y = values α β E x y * f₂ x y := by
  classical
  let k := Fintype.card H / 10
  let differences : Finset (H × H) := {p | f₁ p.1 p.2 ≠ f₂ p.1 p.2}
  have few : #differences < #(range (k + 1) ×ˢ range (k + 1)) := by
    have count : #differences * 128 ≤ Fintype.card (H × H) := (pr_le_one_div_iff 128).1 close
    have square := Nat.mul_self_lt_mul_self (show Fintype.card H < 10 * (k + 1) by omega)
    rw [← Fintype.card_prod, mul_mul_mul_comm] at square
    rw [card_product, card_range]
    omega
  obtain ⟨c, nonzero, vanishes⟩ := exists_vanishing (Z := differences.image (Prod.map α β)) (card_image_le.trans_lt few)
  refine ⟨_, nonzero, ⟨natDegree_swap_ofCoeffs_le fun _ h => mem_range_succ_iff.1 (mem_product.1 h).1,
    natDegree_ofCoeffs_le fun _ h => mem_range_succ_iff.1 (mem_product.1 h).2⟩, fun x y => ?_⟩
  by_cases same : f₁ x y = f₂ x y
  · rw [same]
  · have difference : (x, y) ∈ differences := by simpa [differences]
    exact mul_eq_mul_left_iff.2 (.inr ((values_eq x y).trans (vanishes _ (mem_image_of_mem _ difference))))

/-- If `E P = E f` on every row, then `P = f` except on the few rows where `E` is zero. -/
theorem rowDist_quotient_le (hα : Injective α) (nonzero : E ≠ 0) (hE : (swap E).natDegree ≤ Fintype.card H / 10)
    {row : H → K[X]} (hrow : ∀ x, f x = fun y => (row x).eval (β y))
    (same : ∀ x, atX (α x) (E * P) = atX (α x) E * row x) : rowDist f (values α β P) ≤ 1 / 10 := by
  classical
  have cancel (x y) (h : atX (α x) E ≠ 0) : f x y = values α β P x y := by
    rw [hrow, values_eq, mul_left_cancel₀ h ((map_mul ..).symm.trans (same x))]
  have few := card_le_of_atX_eq_zero nonzero (S := image α {x | atX (α x) E = 0}) (by simp)
  rw [card_image_of_injective _ hα] at few
  calc rowDist f (values α β P)
    _ ≤ (unif H).pr fun x => atX (α x) E = 0 := Law.pr_mono _ fun x ⟨y, ne⟩ => not_not.1 (mt (cancel x y) ne)
    _ ≤ 1 / 10 := (pr_le_one_div_iff 10).2 (by omega)

/-- **Step 1 of Lemma A.1.** One array of low degree in both directions agrees with `f₁` on most columns and with `f₂`
on most rows. -/
theorem exists_nearby_array (hα : Injective α) (hβ : Injective β) (low : 100 * d ≤ Fintype.card H)
    (columns : ∀ y, (f₁ · y) ∈ reedSolomon α (d + 1)) (rows : ∀ x, f₂ x ∈ reedSolomon β (d + 1))
    (close : entryDist f₁ f₂ ≤ 1 / 128) :
    ∃ R, InTensorCode (reedSolomon α (d + 1)) (reedSolomon β (d + 1)) R ∧
      columnDist f₁ R ≤ 1 / 10 ∧ rowDist f₂ R ≤ 1 / 10 := by
  classical
  have side := Fintype.card_pos (α := H)
  have room : Fintype.card H / 10 + d < Fintype.card H := by omega
  -- The array E f₁ = E f₂ has low degree on every column and every row, so it is a polynomial M.
  obtain ⟨E, nonzero, hE, locates⟩ := exists_error_locator α β close
  obtain ⟨M, hM, product⟩ := exists_values_eq (β := β) (f := fun x y => values α β E x y * f₂ x y) hα room
    { column y := by simpa only [locates] using mul_mem_of_degrees ((hE.inTensorCode α β).column y) (columns y)
      row x := mul_mem_of_degrees ((hE.inTensorCode α β).row x) (rows x) }
  -- On every column and every row, E divides M.
  choose column columnDegree hcolumn using fun y => mem_reedSolomon_succ.1 (columns y)
  choose row rowDegree hrow using fun x => mem_reedSolomon_succ.1 (rows x)
  have onColumns (y) : atX (β y) (swap M) = atX (β y) (swap E) * column y :=
    atX_eq_mul hα room hM.1 hE.1 (columnDegree y) fun x => by
      rw [values_swap, values_swap, product, ← locates, congrFun (hcolumn y) x]
  have onRows (x) : atX (α x) M = atX (α x) E * row x :=
    atX_eq_mul hβ room hM.2 hE.2 (rowDegree x) fun y => by rw [product, hrow]
  -- So E divides M.
  obtain ⟨P, rfl, hP⟩ := polishchuk_spielman (A := univ.image α) (B := univ.image β) nonzero hE.1 hE.2 hM.1 hM.2
    (forall_mem_image.2 fun x _ => ⟨_, rowDegree x, onRows x⟩)
    (forall_mem_image.2 fun y _ => ⟨_, columnDegree y, onColumns y⟩) (by
      rw [card_image_of_injective _ hα, card_image_of_injective _ hβ, card_univ, ← add_mul]
      exact Nat.mul_lt_mul_of_pos_right (by omega) side)
  -- The quotient agrees with f₂ on most rows and, after exchanging the variables, with f₁ on most columns.
  refine ⟨values α β P, DegreesLE.inTensorCode hP α β, ?_, rowDist_quotient_le hα nonzero hE.1 hrow onRows⟩
  rw [map_mul Bivariate.swap] at onColumns
  simpa only [columnDist, rowDist, values_swap] using
    rowDist_quotient_le (f := swap f₁) hβ (swap_ne_zero nonzero) ((swap_swap_apply E).symm ▸ hE.2) hcolumn onColumns

end TestableCodes.Robust
