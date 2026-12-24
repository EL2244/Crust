import ConstantNoise.Background.Elimination
import ConstantNoise.Definitions.Compression
import Shared.Probability.Basic
import Shared.Probability.Fourier.Binary
import Shared.Probability.RandomLinear

/-!
# A fresh-looking matrix for every toss

The solver's matrix has `e` spare columns. For each toss it adds random combinations of them to the other columns. The
mean of any test over these combinations still depends on the matrix, but its variance is only 2^-e times as large as
that of the test.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Finset Cube
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k e : ℕ}

/-- Drop the spare bits of the row `z`, and add the rows of `B` that they mark. -/
def refresh (B : Fin e → Str k) (z : Str (k + e)) : Str k := front z + combine (back z) B

omit [DecidableEq ι] in
/-- Refreshing is linear, so the sum of the hidden rows stays their sum. -/
theorem refresh_combine (B : Fin e → Str k) (x : ι → F2) (H : ι → Str (k + e)) :
    refresh B (combine x H) = combine x fun i => refresh B (H i) := by
  have f : front (combine x H) = combine x fun i => front (H i) := by funext c; simp [front, combine_eq_sum]
  have b : back (combine x H) = combine x fun i => back (H i) := by funext c; simp [back, combine_eq_sum]
  simp only [refresh, f, b, combine_combine, combine_add]

/-- Averaging over the combinations keeps only those frequencies that vanish on all the spare columns. -/
theorem ex_sq_average_le (f : (ι × Fin k → F2) → ℝ) (centered : (unif _).ex f = 0) :
    ((unif (ι → Str e)).ex fun spare => (unif (ι × Fin k → F2)).ex fun X =>
      ((unif (Fin e → Str k)).ex fun B => f (X + fun p => combine (spare p.1) B p.2)) ^ 2) ≤
      1 / 2 ^ e * (unif _).ex fun X => f X ^ 2 := by
  let image (y : ι × Fin k → F2) (spare : ι → Str e) (q : Fin e × Fin k) : F2 := combine (fun i => y (i, q.2)) spare q.1
  have kept (y spare) : ((unif (Fin e → Str k)).ex fun B => bitSign (y ⬝ᵥ fun p => combine (spare p.1) B p.2)) =
      if image y spare = 0 then 1 else 0 := by
    rw [← ex_bitSign_dotProduct, ← ex_unif_equiv (Equiv.curry (Fin e) (Fin k) F2)]
    refine Law.ex_congr _ fun B => congrArg _ ?_
    simp only [dotProduct, image, combine_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type_right,
      mul_sum, sum_mul, mul_assoc]
    exact sum_congr rfl fun c _ => sum_comm
  have rare (y : ι × Fin k → F2) (hy : y ≠ 0) : ((unif (ι → Str e)).pr fun spare => image y spare = 0) ≤ 1 / 2 ^ e := by
    obtain ⟨⟨i, c⟩, hi⟩ := Function.ne_iff.1 hy
    have uniform := law_sum_smul (V := Str e) (c := fun i => y (i, c)) fun zero => hi (congrFun zero i)
    refine (Law.pr_mono _ fun spare h => ?_).trans ((pr_eq_of_unif uniform 0).le.trans (by simp))
    exact funext fun q => congrFun h (q, c)
  simp only [← parseval_coeffAt, coeffAt_ex, coeffAt_comp_add, Law.ex_mul_const, kept, Law.ex_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y = 0
  · simp [hy, coeffAt_zero, centered]
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (rare y hy) (sq_nonneg _))
    rw [Law.pr_eq, ← Law.ex_mul_const]
    exact Law.ex_congr _ fun spare => by split <;> simp

/-- **The variance of a coin** over the instance `H`, if `ψ X` is its probability for the refreshed matrix `X`. -/
theorem refresh_variance (ψ : (ι → Str k) → ℝ) (ψ0 : ∀ X, 0 ≤ ψ X) (ψ1 : ∀ X, ψ X ≤ 1) :
    ((unif (ι → Str (k + e))).ex fun H =>
      (((unif (Fin e → Str k)).ex fun B => ψ fun i => refresh B (H i)) - (unif _).ex ψ) ^ 2) ≤
      1 / 2 ^ e * (unif _).ex ψ := by
  let matrix := Equiv.curry ι (Fin k) F2
  let split : (ι → Str (k + e)) ≃ (ι → Str e) × (ι × Fin k → F2) :=
    { toFun := fun H => (fun i => back (H i), fun p => front (H p.1) p.2)
      invFun := fun p i => Fin.append (fun c => p.2 (i, c)) (p.1 i)
      left_inv := fun H => funext fun i => Fin.append_castAdd_natAdd
      right_inv := fun p => by unfold front back; simp only [Fin.append_left, Fin.append_right] }
  have main := ex_sq_average_le (e := e) (fun X => ψ (matrix X) - (unif _).ex ψ)
    (by rw [Law.ex_sub, ex_unif_equiv, Law.ex_const, sub_self])
  refine le_trans (le_of_eq ?_) (main.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · simp only [Law.ex_sub, Law.ex_const]
    exact (ex_unif_equiv split fun p => (((unif (Fin e → Str k)).ex fun B =>
      ψ (matrix (p.2 + fun q => combine (p.1 q.1) B q.2))) - (unif _).ex ψ) ^ 2).trans (ex_unif_pair _)
  · rw [ex_unif_equiv matrix fun X => (ψ X - (unif _).ex ψ) ^ 2, ← Law.variance, Law.variance_eq]
    exact (sub_le_self _ (sq_nonneg _)).trans (Law.ex_mono _ fun X => by nlinarith [ψ0 X, ψ1 X])

end ConstantNoise.Decoding
