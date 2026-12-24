import ConstantNoise.Background.Elimination
import ConstantNoise.LPN.Coins
import Shared.Algebra.Counting.RandomMatrix

/-!
# Eliminating the second part

A batch is made from `b` samples whose second parts are linearly independent. Row operations turn these parts into the
unit vectors. The batch is good if none of the samples is noisy, which the solver can only guess.
-/

noncomputable section
namespace ConstantNoise.LPN
variable {b k : ℕ}

/-- The sums of the samples `x` that should have the unit vectors as their second parts. -/
def rowReduced (x : Fin b → Equation (b + k)) (l : Fin b) : Equation (b + k) :=
  ∑ j, pseudoInverse (fun j => front (x j).1) l j • x j

/-- The rows of a square matrix are independent exactly if elimination turns them into the unit vectors. -/
theorem independent_iff_reduces {A : Fin b → Str b} :
    LinearIndependent F2 A ↔ ∀ l, combine (pseudoInverse A l) A = Pi.single l 1 := by
  have product (B : Fin b → Str b) : Matrix.of B * Matrix.of A = 1 ↔ ∀ l, combine (B l) A = Pi.single l 1 := by
    simp [← Matrix.ext_iff, funext_iff, combine_eq_sum, Matrix.mul_apply, Matrix.one_eq_pi_single]
  refine ((Matrix.linearIndependent_rows_iff_isUnit (A := .of A)).trans isUnit_iff_exists_inv').trans
    ⟨fun ⟨B, inverse⟩ l => ?_, fun h => ⟨_, (product _).2 h⟩⟩
  simpa only [(product (Matrix.of.symm B)).1 inverse, single_combine] using combine_pseudoInverse A (Matrix.of.symm B l)

def batchOf (x : Fin b → Equation (b + k)) : Batch b k := fun l => (back (rowReduced x l).1, (rowReduced x l).2)

/-- Samples without noise give a good batch. -/
theorem good_batchOf {s : Str (b + k)} {x : Fin b → Equation (b + k)}
    (independent : LinearIndependent F2 fun j => front (x j).1) (exact : ∀ j, errorOf s (x j) = 0) :
    Good s (batchOf x) := fun l => by
  have holds : errorOf s (rowReduced x l) = 0 := by simp [rowReduced, map_sum, exact]
  have unit : front (rowReduced x l).1 = Pi.single l 1 := by
    refine Eq.trans (funext fun i => ?_) (independent_iff_reduces.1 independent l)
    simp only [rowReduced, combine_eq_sum, front, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply]
  rw [errorOf_apply, dotProduct_split, unit, single_dotProduct] at holds
  rw [errorOf_apply, batchOf]
  linear_combination holds

theorem pr_independent : 1 / 4 ≤ (unif (Fin b → Str b)).pr (LinearIndependent F2 ·) :=
  (Matrix.quarter_lt_pr_isUnit (n := Fin b) (K := F2)).le.trans
    (Law.pr_mono _ fun _ => Matrix.linearIndependent_rows_iff_isUnit.2)

open Classical in
/-- Try up to `tries` times to find independent samples. -/
def drawBatch (s : Str (b + k)) : (tries : ℕ) → Law (Batch b k)
  | 0 => .pure 0
  | tries + 1 => ((sampleOff s 0).iid (Fin b)).bind fun x =>
    if LinearIndependent F2 fun j => front (x j).1 then .pure (batchOf x) else drawBatch s tries

/-- A batch is good about as often as `b` samples are free of noise. -/
theorem pr_good_drawBatch (s : Str (b + k)) (tries : ℕ) :
    (15 / 16) ^ b * (1 - (3 / 4) ^ tries) ≤ (drawBatch s tries).pr (Good s) := by
  classical
  induction tries with
  | zero => simpa using Law.pr_nonneg _ _
  | succ tries ih =>
    have quiet : (noiseBit.iid (Fin b)).mass 0 = (15 / 16) ^ b := by
      rw [Law.mass_pi]
      simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [noiseBit, mass_bernoulliBit (by norm_num) (by norm_num), ite_eq_right zero_ne_one]
      norm_num
    have fronts : (law fun (v : Fin b → Str (b + k)) j => front (v j)) = unif _ := by
      rw [law_pi_eq_pi fun _ => front, unif_fun]
      refine congrArg (Law.iid · (Fin b)) (Law.ext' fun φ => ?_)
      simp only [ex_law, ex_unif_append, front_append, Law.ex_const]
    have often := pr_independent (b := b)
    rw [← fronts, pr_law] at often
    simp only [drawBatch, sampleOff, Law.iid, Law.pi_bind, Law.pi_map, ← unif_pi, Law.bind_bind, Law.map_bind, Law.pr_bind]
    refine le_trans ?_ (Law.ex_mono _ (φ := fun v : Fin b → Str (b + k) =>
      if LinearIndependent F2 fun j => front (v j) then (15 / 16) ^ b else (15 / 16) ^ b * (1 - (3 / 4) ^ tries))
      fun v => ?_)
    · rw [Law.ex_ite, pow_succ]
      linarith [mul_le_mul_of_nonneg_right often (show (0 : ℝ) ≤ (15 / 16) ^ b * (3 / 4) ^ tries by positivity)]
    · split_ifs with independent
      · refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg _ _) 0)
        rw [Law.pr_pure, ite_eq_left, mul_one]
        exacts [quiet.ge, good_batchOf independent fun j => by simp [errorOf_apply]]
      · rwa [Law.ex_const]

end ConstantNoise.LPN
