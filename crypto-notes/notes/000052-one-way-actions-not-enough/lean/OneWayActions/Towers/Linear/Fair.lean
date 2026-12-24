import OneWayActions.Towers.Linear.Hash
import OneWayActions.Towers.Linear.RandomRows
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.Abelian

/-!
# The short hashes that come from a long one are a fair sample

This is Lemma 7.1, for bounded functions, and with uniform matrices in place of the paper's uniform subspaces. For a fixed
`R`, a function of `R * W` has only those Fourier frequencies in `W` that lie in the row space of `R`. A given frequency
rarely does. So the functions for different `R` are nearly orthogonal, and their mean is small.

Lemma 7.2 needs the same when one combination `a` of the rows of `W` is held fixed, so we prove that form directly.
-/

noncomputable section
namespace OneWayActions
open Matrix Classical AddChar
open Fintype (card)

/-- If every frequency occurs in a fraction at most `p` of some bounded functions, then their mean is small. -/
theorem ex_norm_cex_sq_le_of_rare {X K : Type} [AddCommGroup X] [Fintype X] (ν : Law K) (G : K → X → ℂ) {B p : ℝ}
    (bounded : ∀ k x, ‖G k x‖ ≤ B) (rare : ∀ χ, (ν.pr fun k => coeff (G k) χ ≠ 0) ≤ p) :
    ((unif X).ex fun x => ‖ν.cex fun k => G k x‖ ^ 2) ≤ p * B ^ 2 := by
  have cauchySchwarz (c : K → ℂ) : ‖ν.cex c‖ ^ 2 ≤ (ν.pr fun k => c k ≠ 0) * ν.ex fun k => ‖c k‖ ^ 2 :=
    calc _ ≤ (ν.ex fun k => if c k ≠ 0 then ‖c k‖ else 0) ^ 2 := by
          gcongr
          exact (ν.norm_cex_le c).trans_eq (ν.ex_congr fun k => by by_cases zero : c k = 0 <;> simp [zero])
      _ ≤ _ := ν.ex_ite_sq_le _ _
  calc _ = ∑ χ, ‖ν.cex fun k => coeff (G k) χ‖ ^ 2 := by rw [← parseval]; simp only [coeff_cex]
    _ ≤ ∑ χ, p * ν.ex fun k => ‖coeff (G k) χ‖ ^ 2 := Finset.sum_le_sum fun χ _ =>
        (cauchySchwarz _).trans (mul_le_mul_of_nonneg_right (rare χ) (ν.ex_nonneg _ fun _ => sq_nonneg _))
    _ = p * ν.ex fun k => (unif X).ex fun x => ‖G k x‖ ^ 2 := by rw [← Finset.mul_sum, ← Law.ex_sum]; simp only [parseval]
    _ ≤ p * B ^ 2 := mul_le_mul_of_nonneg_left
        (ν.ex_le_const fun k => Law.ex_le_const _ fun x => pow_le_pow_left₀ (norm_nonneg _) (bounded k x) 2)
        ((ν.pr_nonneg _).trans (rare 1))

theorem norm_cex_le_one {K : Type} (ν : Law K) {f : K → ℂ} (bounded : ∀ k, ‖f k‖ ≤ 1) : ‖ν.cex f‖ ≤ 1 :=
  (ν.norm_cex_le f).trans (ν.ex_le_const bounded)

variable {F ι : Type} [Field F] [Fintype F] [Fintype ι] {ρ m : ℕ}

/-- A character of matrices has a frequency vector for each column. -/
theorem exists_frequencies {ψ : AddChar F ℂ} (primitive : ψ.IsPrimitive) (χ : AddChar (Matrix (Fin m) ι F) ℂ) :
    ∃ v : ι → Fin m → F, ∀ D, χ D = ψ (∑ j, v j ⬝ᵥ fun i => D i j) := by
  let unflatten : (ι × Fin m → F) →+ Matrix (Fin m) ι F := ⟨⟨fun x => of fun i j => x (j, i), rfl⟩, fun _ _ => rfl⟩
  obtain ⟨v, eq⟩ := primitive.dot_bijective.2 (χ.compAddMonoidHom unflatten)
  refine ⟨fun j i => v (j, i), fun D => ?_⟩
  have flattened : ψ.dot v (fun p => D p.2 p.1) = χ D := DFunLike.congr_fun eq _
  simp only [← flattened, dot_apply, dotProduct, Fintype.sum_prod_type]

/-- Take a character that is not a function of `a ᵥ* W`. It is usually not a function of `a ᵥ* W` and `R * W` either. -/
theorem exists_not_trivial_on_kernel (χ : AddChar (Matrix (Fin m) ι F) ℂ) {a : Fin m → F} {D : Matrix (Fin m) ι F}
    (orthogonal : a ᵥ* D = 0) (nontrivial : χ D ≠ 1) : ∃ v, ∀ R : Matrix (Fin ρ) (Fin m) F, ¬Reaches R a v →
      ∃ D : Matrix (Fin m) ι F, R * D = 0 ∧ a ᵥ* D = 0 ∧ χ D ≠ 1 := by
  obtain ⟨ψ, primitive⟩ := exists_isPrimitive F
  obtain ⟨v, χ_eq⟩ := exists_frequencies primitive χ
  obtain ⟨j, new⟩ : ∃ j, ∀ t : F, t • a ≠ v j := by
    by_contra! multiples
    choose t eq using multiples
    have column (j : ι) : (a ⬝ᵥ fun i => D i j) = 0 := congrFun orthogonal j
    simp [χ_eq, ← eq, column] at nontrivial
  refine ⟨v j, fun R far => ?_⟩
  obtain ⟨s, kernel, orthogonal, nonzero⟩ := exists_dotProduct_ne_zero_of_not_reaches far new
  obtain ⟨t, moved⟩ := ne_one_iff.1 (primitive nonzero)
  let column (k : ι) : Fin m → F := (if k = j then t else 0) • s
  refine ⟨of fun i k => column k i, Matrix.ext fun i k => ?_, funext fun k => ?_, ?_⟩
  · show (R *ᵥ column k) i = 0
    rw [mulVec_smul, kernel, smul_zero, Pi.zero_apply]
  · show a ⬝ᵥ column k = 0
    rw [dotProduct_smul, orthogonal, smul_zero]
  · rw [χ_eq]
    show ψ (∑ k, v k ⬝ᵥ column k) ≠ 1
    simp only [column, dotProduct_smul]
    simpa [mul_comm] using moved

section Deviation
variable (a : Fin m → F) (k : (ι → F) → Matrix (Fin ρ) ι F → ℂ) {R : Matrix (Fin ρ) (Fin m) F}
  {χ : AddChar (Matrix (Fin m) ι F) ℂ}

/-- Let `k` be a function of a short key and of the combination `a` of the rows of the long key `W`. This is how far its
value at the short key `R * W` is from its mean over all short keys. -/
def deviation (R : Matrix (Fin ρ) (Fin m) F) (W : Matrix (Fin m) ι F) : ℂ := k (a ᵥ* W) (R * W) - (unif _).cex (k (a ᵥ* W))

/-- A character does not occur in the deviation if some shift leaves the deviation alone and changes the character. -/
theorem coeff_deviation_of_shift {D : Matrix (Fin m) ι F} (kernel : R * D = 0) (orthogonal : a ᵥ* D = 0) (moved : χ D ≠ 1) :
    coeff (deviation a k R) χ = 0 := by
  have unchanged : (fun W => deviation a k R (W + D)) = deviation a k R :=
    funext fun W => by simp [deviation, vecMul_add, Matrix.mul_add, kernel, orthogonal]
  have shifted := coeff_comp_add (deviation a k R) D χ
  rw [unchanged] at shifted
  by_contra occurs
  exact moved ((mul_eq_right₀ occurs).1 shifted.symm)

/-- Nor does a character that is a function of `a ᵥ* W`, if the rows of `R` are independent modulo `a`. For then shifts that
leave the character alone make `R * W` uniform, and over these the deviation has mean zero. -/
theorem coeff_deviation_of_independent (independent : ¬Reaches R a 0)
    (unmoved : ∀ D : Matrix (Fin m) ι F, a ᵥ* D = 0 → χ D = 1) : coeff (deviation a k R) χ = 0 := by
  choose D hits orthogonal using exists_mul_eq_of_not_reaches (ι := ι) independent
  have balanced (W : Matrix (Fin m) ι F) : ((unif _).cex fun V => deviation a k R (W + D V)) = 0 := by
    simp only [deviation, vecMul_add, Matrix.mul_add, hits, orthogonal, add_zero, Law.cex_sub, Law.cex_const]
    exact sub_eq_zero.2 (congrArg (Law.cex · (k (a ᵥ* W))) (law_add_left (R * W)))
  calc coeff (deviation a k R) χ = (unif _).cex fun V => coeff (fun W => deviation a k R (W + D V)) χ := by
        simp only [coeff_comp_add, unmoved _ (orthogonal _), one_mul, Law.cex_const]
    _ = 0 := by
        rw [← coeff_cex]
        simp [balanced, coeff_eq_cex]

/-- So each character occurs in the deviation for only a few `R`. -/
theorem pr_coeff_deviation_ne_zero_le (χ : AddChar (Matrix (Fin m) ι F) ℂ) :
    ((unif (Matrix (Fin ρ) (Fin m) F)).pr fun R => coeff (deviation a k R) χ ≠ 0) ≤ card F ^ (ρ + 1) / card F ^ m := by
  by_cases! nontrivial : ∃ D : Matrix (Fin m) ι F, a ᵥ* D = 0 ∧ χ D ≠ 1
  · obtain ⟨D, orthogonal, nontrivial⟩ := nontrivial
    obtain ⟨v, shift⟩ := exists_not_trivial_on_kernel (ρ := ρ) χ orthogonal nontrivial
    refine (Law.pr_mono _ fun R occurs => not_not.1 fun far => ?_).trans (pr_reaches_le a v)
    obtain ⟨D, kernel, orthogonal, moved⟩ := shift R far
    exact occurs (coeff_deviation_of_shift a k kernel orthogonal moved)
  · refine (Law.pr_mono _ fun R occurs => not_not.1 fun independent => ?_).trans (pr_reaches_le a 0)
    exact occurs (coeff_deviation_of_independent a k independent nontrivial)

/-- Hence the sample estimates the mean of `k`, even though `k` sees the combination `a` of the rows of the long key. -/
theorem ex_combineRows_sq_le (bounded : ∀ x V, ‖k x V‖ ≤ 1) :
    ((unif (Matrix (Fin m) ι F)).ex fun W => ‖(combineRows ρ W).cex (k (a ᵥ* W)) - (unif _).cex (k (a ᵥ* W))‖ ^ 2) ≤
      card F ^ (ρ + 1) / card F ^ m * 2 ^ 2 := by
  have le_two (R : Matrix (Fin ρ) (Fin m) F) (W : Matrix (Fin m) ι F) : ‖deviation a k R W‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [bounded (a ᵥ* W) (R * W), norm_cex_le_one (unif _) (bounded (a ᵥ* W))])
  have small := ex_norm_cex_sq_le_of_rare (unif _) (deviation a k) le_two (pr_coeff_deviation_ne_zero_le a k)
  simp only [deviation, Law.cex_sub, Law.cex_const] at small
  exact small

end Deviation

/-- **Lemma 7.1.** Random combinations of the rows of a long hash are a fair sample of the short hashes. -/
theorem isFair_combineRows (ρ m : ℕ) : IsFair (unif (Matrix (Fin ρ) ι F)) (unif (Matrix (Fin m) ι F)) (combineRows ρ)
    (card F ^ (ρ + 1) / card F ^ m * 2 ^ 2) := by
  intro f bounded
  simpa only [Law.cex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    ex_combineRows_sq_le (m := m) 0 (fun _ V => (f V : ℂ)) fun _ V => by simpa using bounded V

end OneWayActions
