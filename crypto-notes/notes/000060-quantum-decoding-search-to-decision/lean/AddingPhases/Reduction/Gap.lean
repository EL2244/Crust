import Mathlib
import AddingPhases.Reduction.Decoders
import Shared.Complexity.Math.F2
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.Binary
import Shared.Probability.RandomLinear

/-!
# Lemma 4.1: one matrix stands for all

Mixing `c` spare checks into one matrix gives a family of matrices that is as representative as `2 ^ c` independent samples. A
right guess turns this family into syndromes and a wrong guess into random strings, so the gap `G(x)` is close to `χ(x) δ`.
Here and in the following files, the paper's sign `χ(x)` is `bitSign (x ⬝ᵥ e)`.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Finset

variable {n r c : ℕ}

/-! ## Fourier analysis on matrices -/

/-- The Fourier coefficient of `f` at the matrix `K`. -/
def matrixCoeff (f : Matrix (Fin r) (Fin n) F2 → ℝ) (K : Matrix (Fin r) (Fin n) F2) : ℝ :=
  (unif _).ex fun A => f A * bitSign (K * Aᵀ).trace

/-- Parseval's identity. -/
theorem sum_matrixCoeff_sq (f : Matrix (Fin r) (Fin n) F2 → ℝ) : ∑ K, matrixCoeff f K ^ 2 = (unif _).ex fun A => f A ^ 2 := by
  let entries : (Fin r × Fin n → F2) ≃ Matrix (Fin r) (Fin n) F2 := (Equiv.curry _ _ _).trans of
  rw [← entries.sum_comp, ← ex_unif_equiv entries, ← Cube.parseval_coeffAt]
  refine sum_congr rfl fun K _ => congrArg (· ^ 2) ?_
  rw [matrixCoeff, ← ex_unif_equiv entries]
  refine Law.ex_congr _ fun A => ?_
  rw [dotProduct, Fintype.sum_prod_type]
  rfl

/-- In the coefficient `K` of the mixed function, the mean over `M` leaves only the frequency `K Sᵀ` of `M`. -/
theorem matrixCoeff_mixed (ψ : Matrix (Fin r) (Fin n) F2 → Matrix (Fin r) (Fin c) F2 → ℝ) (S : Matrix (Fin c) (Fin n) F2)
    (K : Matrix (Fin r) (Fin n) F2) :
    matrixCoeff (fun X => (unif _).ex fun M : Matrix (Fin r) (Fin c) F2 => ψ (X + M * S) M) K =
      matrixCoeff (fun M => matrixCoeff (ψ · M) K) (K * Sᵀ) := by
  simp only [matrixCoeff, ← Law.ex_mul_const]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun M => Eq.trans (Law.ex_congr _ fun X => ?_) (ex_unif_comp (law_add_right (M * S)) _)
  rw [transpose_add, transpose_mul, Matrix.mul_add, trace_add, bitSign_add, Matrix.mul_assoc, mul_assoc, mul_assoc,
    bitSign_mul_self, mul_one]

/-- If `K` has a nonzero row, then the products of this row with the `c` rows of `S` are uniform. -/
theorem pr_frequency_le {K : Matrix (Fin r) (Fin n) F2} (hK : K ≠ 0) (T : Matrix (Fin r) (Fin c) F2) :
    (unif (Matrix (Fin c) (Fin n) F2)).pr (fun S => K * Sᵀ = T) ≤ 1 / 2 ^ c := by
  obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := Function.ne_iff.1 hK
  calc _ ≤ (unif (Matrix (Fin c) (Fin n) F2)).pr fun S => S *ᵥ K i = T i :=
        Law.pr_mono _ fun S (h : K * Sᵀ = T) => h ▸ funext fun k => dotProduct_comm (S k) (K i)
    _ = 1 / 2 ^ c := by rw [pr_eq_of_unif (law_mulVec hi)]; simp

/-! ## Mixing in the spare checks -/

/-- **Equation (4.1).** The mean over `M` divides the variance by `2 ^ c`. -/
theorem mixing (ψ : Matrix (Fin r) (Fin n) F2 → Matrix (Fin r) (Fin c) F2 → ℝ)
    (centred : ((unif _).ex fun M => (unif _).ex fun A => ψ A M) = 0) :
    ((unif (Matrix (Fin c) (Fin n) F2)).ex fun S => (unif _).ex fun X =>
      ((unif (Matrix (Fin r) (Fin c) F2)).ex fun M => ψ (X + M * S) M) ^ 2) ≤
      1 / 2 ^ c * (unif _).ex fun M => (unif _).ex fun A => ψ A M ^ 2 := by
  let coeff (K) := matrixCoeff fun M => matrixCoeff (ψ · M) K
  have rarely_survives (K) :
      ((unif (Matrix (Fin c) (Fin n) F2)).ex fun S => coeff K (K * Sᵀ) ^ 2) ≤ 1 / 2 ^ c * ∑ T, coeff K T ^ 2 := by
    by_cases hK : K = 0
    · have vanishes : coeff 0 0 = 0 := by simpa [coeff, matrixCoeff] using centred
      simp only [hK, Matrix.zero_mul, vanishes, Law.ex_const, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    · rw [← ex_law (fun S : Matrix (Fin c) (Fin n) F2 => K * Sᵀ) (coeff K · ^ 2), Law.ex_eq_sum_mass, mul_sum]
      exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (pr_frequency_le hK T) (sq_nonneg _)
  calc _ = ∑ K, (unif (Matrix (Fin c) (Fin n) F2)).ex fun S => coeff K (K * Sᵀ) ^ 2 := by
        rw [← Law.ex_sum]
        exact Law.ex_congr _ fun S => by simp only [← sum_matrixCoeff_sq, matrixCoeff_mixed, coeff]
    _ ≤ ∑ K, 1 / 2 ^ c * ∑ T, coeff K T ^ 2 := sum_le_sum fun K _ => rarely_survives K
    _ = _ := by simp only [← mul_sum, coeff, sum_matrixCoeff_sq, ← Law.ex_sum]

/-- A function with values in `[0, 1]` has variance at most 1/4. -/
theorem mixing_of_bounded (ψ : Matrix (Fin r) (Fin n) F2 → Matrix (Fin r) (Fin c) F2 → ℝ) (h : ∀ A M, 0 ≤ ψ A M ∧ ψ A M ≤ 1) :
    ((unif (Matrix (Fin c) (Fin n) F2)).ex fun S => (unif _).ex fun X =>
      (((unif (Matrix (Fin r) (Fin c) F2)).ex fun M => ψ (X + M * S) M) - (unif _).ex fun M => (unif _).ex (ψ · M)) ^ 2) ≤
      1 / 2 ^ c * (1 / 4) := by
  have mixed := mixing (fun A M => ψ A M - (unif _).ex fun M => (unif _).ex (ψ · M)) (by simp [Law.ex_sub])
  simp only [Law.ex_sub, Law.ex_const] at mixed
  refine mixed.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Law.variance_le_of_bounded (μ := (unif _).prod (unif _)) (X := fun p => ψ p.2 p.1) fun p _ => h p.2 p.1).trans
    (by norm_num)

/-! ## Right and wrong guesses -/

variable [NeZero c]

/-- The spare rows `S`, after `x` has been added to one of them, and the first rows `X`. -/
def splitRows (x : Str n) (H : Matrix (Fin (r + c)) (Fin n) F2) : Matrix (Fin c) (Fin n) F2 × Matrix (Fin r) (Fin n) F2 :=
  (H.submatrix (Fin.natAdd r) id + of (Pi.single 0 x), H.submatrix (Fin.castAdd c) id)

/-- They are uniform and independent. -/
theorem law_splitRows (x : Str n) : law (splitRows (r := r) (c := c) x) = unif _ :=
  law_bijective <| Function.bijective_iff_has_inverse.2
    ⟨fun p => of (Fin.append (of.symm p.2) (of.symm (p.1 - of (Pi.single 0 x)))),
      fun H => by ext i j; induction i using Fin.addCases <;> simp [splitRows], fun p => by ext <;> simp [splitRows]⟩

/-- The distinguisher is shown `A = X + M S` and its syndrome, to which a wrong guess adds a column of `M`. -/
theorem mix_syndrome (H : Matrix (Fin (r + c)) (Fin n) F2) (e x : Str n) (b : F2) (M : Matrix (Fin r) (Fin c) F2) :
    mix (H, H *ᵥ e) x b M =
      letI A := (splitRows x H).2 + M * (splitRows x H).1
      (A, A *ᵥ e + M *ᵥ Pi.single 0 (b - x ⬝ᵥ e)) := by
  have guessed : addGuess (spareChecks (H, H *ᵥ e)) x b =
      ((splitRows x H).1, (splitRows x H).1 *ᵥ e + Pi.single 0 (b - x ⬝ᵥ e)) := by
    refine Prod.ext (Matrix.ext fun k j => ?_) (funext fun k => ?_) <;> by_cases hk : k = 0 <;>
      simp [addGuess, spareChecks, splitRows, hk, mulVec, dotProduct, add_mul, sum_add_distrib]
  rw [mix, guessed, mulVec_add, mulVec_mulVec, add_mulVec (splitRows x H).2, add_assoc]
  rfl

/-- How often `D` accepts a right guess (`error = 0`) or a wrong one, on average over all matrices. -/
def idealAcceptance (D : Test n r) (e : Str n) (error : F2) : ℝ :=
  if error = 0 then (unif (Matrix (Fin r) (Fin n) F2)).ex fun A => accepts D (A, A *ᵥ e) else (unif _).ex (accepts D)

/-- With one matrix, each guess is accepted about as often as on average over all matrices. -/
theorem acceptance_of_guess (D : Test n r) (e x : Str n) (b : F2) :
    ((unif (Matrix (Fin (r + c)) (Fin n) F2)).ex fun H =>
      (((unif _).ex fun M => accepts D (mix (H, H *ᵥ e) x b M)) - idealAcceptance D e (b - x ⬝ᵥ e)) ^ 2) ≤
      1 / 2 ^ c * (1 / 4) := by
  let ψ (A : Matrix (Fin r) (Fin n) F2) (M : Matrix (Fin r) (Fin c) F2) := accepts D (A, A *ᵥ e + M *ᵥ Pi.single 0 (b - x ⬝ᵥ e))
  have mean : ((unif _).ex fun M => (unif _).ex (ψ · M)) = idealAcceptance D e (b - x ⬝ᵥ e) := by
    by_cases right : b - x ⬝ᵥ e = 0
    · simp [ψ, idealAcceptance, right]
    · have column : (Pi.single 0 (b - x ⬝ᵥ e) : Str c) ≠ 0 := fun h => right (by simpa using congrFun h 0)
      rw [idealAcceptance, ite_eq_right right, Law.ex_comm, ex_unif_pair]
      exact Law.ex_congr _ fun A => (ex_unif_comp (law_mulVec column) fun y => accepts D (A, A *ᵥ e + y)).trans
        (ex_unif_comp (law_add_left _) fun s => accepts D (A, s))
  refine le_of_eq_of_le ?_ (mixing_of_bounded ψ fun _ _ => ⟨Law.mass_nonneg _ _, Law.mass_le_one _ _⟩)
  simp only [mix_syndrome, mean]
  exact (ex_unif_comp (law_splitRows x) fun p =>
    (((unif (Matrix (Fin r) (Fin c) F2)).ex fun M => ψ (p.2 + M * p.1) M) - idealAcceptance D e (b - x ⬝ᵥ e)) ^ 2).trans
    (ex_unif_pair _)

/-- The difference `G(x) - χ(x) δ`, for the decoder's matrix `H`. -/
def deviation (D : Test n r) (e : Str n) (H : Matrix (Fin (r + c)) (Fin n) F2) (x : Str n) : ℝ :=
  gap D (H, H *ᵥ e) x - bitSign (x ⬝ᵥ e) * edge D e

/-- **Lemma 4.1.** At every single `x`, the gap is the advantage with the sign of the parity `⟨x, e⟩`, up to a mean square error
of `2⁻ᶜ`. -/
theorem one_matrix_stands_for_all (D : Test n r) (e x : Str n) :
    ((unif (Matrix (Fin (r + c)) (Fin n) F2)).ex fun H => deviation D e H x ^ 2) ≤ 1 / 2 ^ c := by
  let error (b : F2) (H : Matrix (Fin (r + c)) (Fin n) F2) : ℝ :=
    ((unif _).ex fun M => accepts D (mix (H, H *ᵥ e) x b M)) - idealAcceptance D e (b - x ⬝ᵥ e)
  have ideal (p : F2) : bitSign p * edge D e = idealAcceptance D e (0 - p) - idealAcceptance D e (1 - p) := by
    obtain rfl | rfl := F2.eq_zero_or_one p
    all_goals simp [idealAcceptance, edge]
  have triangle (H) : deviation D e H x ^ 2 ≤ 2 * (error 0 H ^ 2 + error 1 H ^ 2) := by
    rw [show deviation D e H x = error 0 H - error 1 H by simp only [deviation, gap, ideal, error]; ring]
    linarith [sq_nonneg (error 0 H + error 1 H)]
  have small (b : F2) : ((unif _).ex fun H => error b H ^ 2) ≤ 1 / 2 ^ c * (1 / 4) := acceptance_of_guess D e x b
  refine (Law.ex_mono _ triangle).trans ?_
  rw [Law.ex_const_mul, Law.ex_add]
  linarith [small 0, small 1]

end AddingPhases
