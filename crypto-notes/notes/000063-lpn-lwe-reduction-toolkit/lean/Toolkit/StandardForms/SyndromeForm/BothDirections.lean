import Toolkit.StandardForms.SyndromeForm.DualCode
/-!
# From labels to a syndrome, and back

Each of the four reductions computes the dual of the matrix that it is given. By `Completion.duality`, that dual is as good
as a uniform matrix. It remains to follow the labels or the syndrome at a fixed invertible completion `T`.

In the reductions, `d.1` says whether the completion succeeded, `d.2.2` is the dual, and `d.2.1` inverts the given matrix.
-/
namespace Toolkit.SyndromeForm
noncomputable section
open Classical Law Matrix Completion
open Fintype (card)
variable {R m n r : Type} [CommRing R] [Finite R] [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n]
  [DecidableEq r] {B : Operations} {c : ℕ}

/-! ## From the plain problem to the parity-check form -/

section
variable (ι : n ⊕ r ≃ m) (t : ℕ) (χ : Law (m → R))

/-- Given `(A, b)`, find parity checks `H` for `A`, and call the solver on `(H, H b)`. -/
def test (D : Samples R r m → Law Bool) (x : Samples R m n) : Law Bool := do
  let d ← dual ι t x.1ᵀ
  let answer ← D (d.2.2, d.2.2 *ᵥ x.2)
  pure (if d.1 = true then answer else false)

/-- For search, the solver returns the error, and the reduction decodes the codeword `b - e`. -/
def solve (D : Samples R r m → Law (m → R)) (x : Samples R m n) : Law (n → R) := do
  let d ← dual ι t x.1ᵀ
  let e ← D (d.2.2, d.2.2 *ᵥ x.2)
  pure (d.2.1 *ᵥ (x.2 - e))

/-- Since `H A = 0`, real labels give `H b = H e`, and uniform labels give a uniform syndrome. -/
theorem test_adv (D : Samples R r m → Law Bool) :
    (noisy (unif _) χ (pure 0)).adv D ≤ bound R m n r t ((plain R m n χ).adv (test ι t D)) := by
  rw [bound, plain, noisy_adv, noisy_adv]
  refine (duality ι t _ (abs_matrixGap_le _ _ _)).trans (le_of_eq ?_)
  rw [← ex_transpose]
  refine congrArg (|·| / _ + _) (ex_congr _ fun A => ?_)
  have accepts (b) : acc (test ι t D) (A, b) = (complete ι t Aᵀ).ex fun T =>
      if IsUnit T.det then acc D (bot ι T⁻¹ᵀ, bot ι T⁻¹ᵀ *ᵥ b) else 0 := by
    simp only [acc, test, dual, bind_assoc, pure_bind, invert]
    rw [pr_bind']
    exact ex_congr _ fun T => by by_cases h : IsUnit T.det <;> simp [h]
  simp only [matrixGap, accepts, ex_comm _ (complete ι t Aᵀ)]
  rw [← ex_sub]
  refine ex_complete_congr ι t fun T completes => ?_
  split_ifs with invertible
  · obtain ⟨-, checks, onto, -⟩ := blocks ι invertible
    rw [completes, transpose_transpose] at checks
    rw [syndrome_uniform onto fun y => acc D (_, y)]
    simp [mulVec_add, checks]
  · simp

/-- If the solver finds the error, then the reduction finds the secret. -/
theorem solve_adv (D : Samples R r m → Law (m → R)) :
    (noisySearch (unif _) χ (pure 0)).adv D ≤ bound R m n r t ((plainSearch R m n χ).adv (solve ι t D)) := by
  rw [plainSearch, noisySearch_adv, noisySearch_adv]
  refine duality_le ι t _ (fun _ => ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => pr_nonneg _ _)
    (fun _ => ex_le_const _ fun _ => ex_le_const _ fun _ => pr_le_one _ _) ?_
  rw [← ex_transpose]
  refine ex_mono _ fun A => ?_
  simp only [solve, dual, bind_assoc, pure_bind, invert]
  simp only [bind_pure_comp, map_eq, pr_bind', pr_map, ex_comm _ (complete ι t Aᵀ), ex_pure', add_zero]
  refine ex_complete_mono ι t fun T completes => ?_
  split_ifs with invertible
  · obtain ⟨decodes, checks, -⟩ := blocks ι invertible
    rw [completes, transpose_transpose] at checks decodes
    refine ((unif (n → R)).ex_const _).ge.trans (ex_mono _ fun s => ex_mono _ fun e => ?_)
    rw [mulVec_add, mulVec_mulVec, checks, zero_mulVec, zero_add]
    exact pr_mono _ fun y found => by simp [found, decodes]
  · exact ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => pr_nonneg _ _

include ι in
/-- The two reductions, with their steps. Inverting a matrix costs `c`. -/
theorem forward [Arith B R] (inverts : Computes B (invert : Matrix m m R → _) c) :
    ReducesBoth B ⟨unif (Matrix m n R), unif _, χ⟩ ⟨unif (Matrix r m R), χ, pure 0⟩
      ((t + 4) * (c + 6 * (card m + 1) ^ 2)) (bound R m n r t) := by
  have size : card m = card n + card r := by simpa using (Fintype.card_congr ι).symm
  have duals := dual_program inverts ι t
  constructor
  · refine .one (W := test ι t) ?_ fun D ε small => (test_adv ι t χ D).trans (bound_mono t small)
    unfold test; calls! [duals]; rw [size]; cost
  · refine .one (W := solve ι t) ?_ fun D ε small => (solve_adv ι t χ D).trans (bound_mono t small)
    unfold solve; calls! [duals]; rw [size]; cost

end

/-! ## The converse -/

section
variable (ι : r ⊕ n ≃ m) (t : ℕ) (χ : Law (m → R))

/-- Given `(H, y)`, find a matrix `A` that generates the code, and draw labels that are uniform among the words with
syndrome `y`. -/
def testBack (D : Samples R m n → Law Bool) (x : Samples R r m) : Law Bool := do
  let d ← dual ι t x.1
  let u ← unif (n → R)
  let answer ← D (d.2.2ᵀ, d.2.2ᵀ *ᵥ u + d.2.1ᵀ *ᵥ x.2)
  pure (if d.1 = true then answer else false)

/-- For search, the solver returns `s`, and the reduction returns `b - A s`. -/
def solveBack (D : Samples R m n → Law (n → R)) (x : Samples R r m) : Law (m → R) := do
  let d ← dual ι t x.1
  let u ← unif (n → R)
  let b ← pure (d.2.2ᵀ *ᵥ u + d.2.1ᵀ *ᵥ x.2)
  let s ← D (d.2.2ᵀ, b)
  pure (b - d.2.2ᵀ *ᵥ s)

/-- A uniform word with the syndrome of `e` is a uniform codeword plus `e`. -/
theorem same_syndrome {T : Matrix m m R} (h : IsUnit T.det) (e : m → R) (F : (m → R) → ℝ) :
    ((unif (n → R)).ex fun u => F ((bot ι T⁻¹ᵀ)ᵀ *ᵥ u + (top ι T⁻¹ᵀ)ᵀ *ᵥ (top ι T *ᵥ e)))
      = (unif (n → R)).ex fun s => F ((bot ι T⁻¹ᵀ)ᵀ *ᵥ s + e) := by
  rw [← ex_unif_add_right (bot ι T *ᵥ e)]
  refine ex_congr _ fun s => congrArg F ?_
  rw [mulVec_add, add_assoc, mulVec_mulVec, mulVec_mulVec, ← add_mulVec, add_comm (_ * _), (blocks ι h).2.2.2, one_mulVec]

/-- A real syndrome gives real labels, and a uniform syndrome gives uniform labels. -/
theorem testBack_adv (D : Samples R m n → Law Bool) :
    (plain R m n χ).adv D ≤ bound R m r n t ((noisy (unif _) χ (pure 0)).adv (testBack ι t D)) := by
  rw [bound, plain, noisy_adv, noisy_adv, ← ex_transpose]
  refine (duality ι t _ fun _ => abs_matrixGap_le _ _ _ _).trans (le_of_eq ?_)
  refine congrArg (|·| / _ + _) (ex_congr _ fun H => ?_)
  have accepts (y) : acc (testBack ι t D) (H, y) = (complete ι t H).ex fun T => if IsUnit T.det then
      (unif (n → R)).ex fun u => acc D ((bot ι T⁻¹ᵀ)ᵀ, (bot ι T⁻¹ᵀ)ᵀ *ᵥ u + (top ι T⁻¹ᵀ)ᵀ *ᵥ y) else 0 := by
    simp only [acc, testBack, dual, bind_assoc, pure_bind, invert]
    rw [pr_bind']
    exact ex_congr _ fun T => by by_cases h : IsUnit T.det <;> simp [h]
  simp only [matrixGap, accepts, ex_pure', add_zero, ex_comm _ (complete ι t H)]
  rw [← ex_sub]
  refine ex_complete_congr ι t fun T completes => ?_
  subst completes
  split_ifs with invertible
  · have onto := congrArg transpose (blocks ι invertible).1
    rw [transpose_mul, transpose_transpose, transpose_one] at onto
    -- A uniform syndrome is the syndrome of a uniform error.
    rw [← syndrome_uniform onto]
    simp only [same_syndrome ι invertible _ fun b => acc D ((bot ι T⁻¹ᵀ)ᵀ, b)]
    rw [ex_comm χ, ex_comm (unif (m → R))]
    simp only [ex_unif_add_left _ fun b => acc D ((bot ι T⁻¹ᵀ)ᵀ, b), ex_const]
  · simp

/-- If the solver finds the secret, then the reduction finds the error. -/
theorem solveBack_adv (D : Samples R m n → Law (n → R)) :
    (plainSearch R m n χ).adv D ≤ bound R m r n t ((noisySearch (unif _) χ (pure 0)).adv (solveBack ι t D)) := by
  rw [plainSearch, noisySearch_adv, noisySearch_adv, ← ex_transpose]
  refine duality_le ι t _ (fun _ => ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => pr_nonneg _ _)
    (fun _ => ex_le_const _ fun _ => ex_le_const _ fun _ => pr_le_one _ _) (ex_mono _ fun H => ?_)
  simp only [solveBack, dual, bind_assoc, pure_bind, invert]
  simp only [bind_pure_comp, map_eq, pr_bind', pr_map, ex_pure', add_zero, ex_comm _ (complete ι t H)]
  refine ex_complete_mono ι t fun T completes => ?_
  subst completes
  split_ifs with invertible
  · rw [ex_comm]
    refine ex_mono _ fun e => ?_
    rw [same_syndrome ι invertible e fun b => (D ((bot ι T⁻¹ᵀ)ᵀ, b)).pr fun s => b - (bot ι T⁻¹ᵀ)ᵀ *ᵥ s = e]
    exact ex_mono _ fun s => pr_mono _ fun y found => by simp [found]
  · exact ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => pr_nonneg _ _

include ι in
/-- The two converse reductions, with their steps. -/
theorem backward [Arith B R] (inverts : Computes B (invert : Matrix m m R → _) c) :
    ReducesBoth B ⟨unif (Matrix r m R), χ, pure 0⟩ ⟨unif (Matrix m n R), unif _, χ⟩
      ((t + 4) * (c + 6 * (card m + 1) ^ 2)) (bound R m r n t) := by
  have size : card m = card r + card n := by simpa using (Fintype.card_congr ι).symm
  have duals := dual_program inverts ι t
  constructor
  · refine .one (W := testBack ι t) ?_ fun D ε small => (testBack_adv ι t χ D).trans (bound_mono t small)
    unfold testBack; calls! [duals]; rw [size]; cost
  · refine .one (W := solveBack ι t) ?_ fun D ε small => (solveBack_adv ι t χ D).trans (bound_mono t small)
    unfold solveBack; calls! [duals]; rw [size]; cost

end

end
end Toolkit.SyndromeForm
