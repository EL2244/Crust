import OneWayActions.Towers.Linear.RandomRows
import Shared.Probability.Fourier.Abelian

/-!
# A random subspace creates no large Fourier coefficient

Restrict a bounded function to the row space of a random matrix `W`. Each Fourier coefficient of the restriction is the sum
of the original coefficients over all the `z` with a given hash `W *ᵥ z`. Only a few of the original coefficients are large.
A fourth moment shows that the many small ones do not add up to a large one (Lemmas 5.2 and 7.2).
-/

noncomputable section
namespace OneWayActions
open Matrix Classical AddChar ComplexConjugate
open Fintype (card)

section AnyGroup
variable {X : Type} [AddCommGroup X]

/-- The product of `f` over the corners of a parallelogram, with alternate corners conjugated. -/
def aroundParallelogram (f : X → ℂ) (p : Fin 3 → X) : ℝ :=
  (f (p 0 + p 1) * conj (f (p 1)) * conj (f (p 0 + p 2) * conj (f (p 2)))).re

theorem aroundParallelogram_le {f : X → ℂ} {B : ℝ} (bounded : ∀ x, ‖f x‖ ^ 2 ≤ B) (p : Fin 3 → X) :
    aroundParallelogram f p ≤ B ^ 2 := by
  have side (x y : X) : ‖f x * conj (f y)‖ ≤ B := by
    rw [norm_mul, Complex.norm_conj]
    linarith [bounded x, bounded y, two_mul_le_add_sq ‖f x‖ ‖f y‖]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, sq]
  exact mul_le_mul (side _ _) (side _ _) (norm_nonneg _) ((norm_nonneg _).trans (side 0 0))

variable [Fintype X]

/-- The sum of the fourth powers of the Fourier coefficients is the mean over parallelograms. This is Parseval's identity for
the autocorrelation. -/
theorem sum_coeff_pow_four (f : X → ℂ) : ∑ χ, ‖coeff f χ‖ ^ 4 = (unif (Fin 3 → X)).ex (aroundParallelogram f) := by
  let correlation (c : X) : ℂ := (unif X).cex fun a => f (c + a) * conj (f a)
  have coefficient (χ : AddChar X ℂ) : coeff correlation χ = conj (coeff f χ) * coeff f χ := by
    simp only [correlation, coeff_cex, mul_comm (f _), coeff_const_mul, coeff_comp_add, ← mul_assoc]
    rw [Law.cex_mul_const, coeff_eq_cex, Law.conj_cex]
    simp
  have triples : law (fun p : X × X × X => ![p.1, p.2.1, p.2.2]) = unif _ :=
    law_bijective ⟨fun _ _ eq => Prod.ext (congrFun eq 0) (Prod.ext (congrFun eq 1) (congrFun eq 2)),
      fun p => ⟨(p 0, p 1, p 2), funext fun i => by fin_cases i <;> rfl⟩⟩
  calc _ = ∑ χ, ‖coeff correlation χ‖ ^ 2 := Finset.sum_congr rfl fun χ _ => by
        rw [coefficient, norm_mul, Complex.norm_conj]
        ring
    _ = (unif X).ex fun c => (correlation c * conj (correlation c)).re := (parseval _).trans <| Law.ex_congr _ fun c => by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    _ = _ := by
        rw [← triples, ex_law, ex_unif_pair]
        refine Law.ex_congr _ fun c => ?_
        rw [ex_unif_pair, Law.conj_cex, ← Law.cex_mul_const]
        simp only [← Law.cex_const_mul]
        rfl

/-- Take the coefficients of square at least `μ` out of a bounded function. They are few, and what is left is still fairly
bounded and has a small fourth moment. -/
theorem exists_large_coeffs {f : X → ℂ} (bounded : ∀ x, ‖f x‖ ≤ 1) {μ : ℝ} (pos : 0 < μ) (le_one : μ ≤ 1) :
    ∃ (Λ : Finset (AddChar X ℂ)) (rest : X → ℂ), Λ.card ≤ 1 / μ ∧ (∀ x, f x = rest x + ∑ χ ∈ Λ, coeff f χ * χ x) ∧
      (∀ x, ‖rest x‖ ^ 2 ≤ 4 / μ) ∧ ∑ χ, ‖coeff rest χ‖ ^ 4 ≤ μ := by
  obtain ⟨Λ, mem⟩ : ∃ Λ : Finset (AddChar X ℂ), ∀ χ, χ ∈ Λ ↔ μ ≤ ‖coeff f χ‖ ^ 2 :=
    ⟨Finset.univ.filter fun χ => μ ≤ ‖coeff f χ‖ ^ 2, by simp⟩
  have bessel (S : Finset (AddChar X ℂ)) : ∑ χ ∈ S, ‖coeff f χ‖ ^ 2 ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans <|
      (parseval f).trans_le (Law.ex_le_const _ fun x => pow_le_one₀ (norm_nonneg _) (bounded x))
  have few : Λ.card ≤ 1 / μ :=
    (le_div_iff₀ pos).2 (le_trans (by simpa using Finset.sum_le_sum fun χ => (mem χ).1) (bessel Λ))
  refine ⟨Λ, fun x => f x - ∑ χ ∈ Λ, coeff f χ * χ x, few, fun x => (sub_add_cancel _ _).symm, fun x => ?_, ?_⟩
  · have part := (sq_sum_le_card_mul_sum_sq.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (bessel Λ))).trans few
    have triangle : ‖f x - ∑ χ ∈ Λ, coeff f χ * χ x‖ ≤ 1 + ∑ χ ∈ Λ, ‖coeff f χ‖ :=
      (norm_sub_le _ _).trans (add_le_add (bounded x) ((norm_sum_le _ _).trans_eq (by simp)))
    rw [← mul_one_div 4]
    linarith [pow_le_pow_left₀ (norm_nonneg _) triangle 2, sq_nonneg (1 - ∑ χ ∈ Λ, ‖coeff f χ‖), (one_le_div pos).2 le_one]
  · refine le_trans ?_ (mul_le_of_le_one_right pos.le (bessel .univ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    simp only [coeff_sub, coeff_sum, coeff_const_mul, coeff_addChar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with large
    · simpa using mul_nonneg pos.le (sq_nonneg ‖coeff f χ‖)
    · rw [sub_zero, show 4 = 2 + 2 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_right (not_le.1 (mt (mem χ).2 large)).le (sq_nonneg _)

end AnyGroup

variable {F ι : Type} [Field F] [Fintype F] [Fintype ι] {m : ℕ}

/-- Three random combinations of the rows of `W` are usually independent and uniform. So the restriction has about the same
fourth moment as the function. -/
theorem ex_fourth_moment_le {f : (ι → F) → ℂ} {B : ℝ} (bounded : ∀ x, ‖f x‖ ^ 2 ≤ B) :
    ((unif (Matrix (Fin m) ι F)).ex fun W => ∑ χ, ‖coeff (fun a => f (a ᵥ* W)) χ‖ ^ 4) ≤
      ∑ χ, ‖coeff f χ‖ ^ 4 + B ^ 2 * (card F ^ 4 / card F ^ m) := by
  have nonneg : 0 ≤ ∑ χ, ‖coeff f χ‖ ^ 4 := by positivity
  have restricted (W : Matrix (Fin m) ι F) :
      aroundParallelogram (fun a => f (a ᵥ* W)) = fun p => aroundParallelogram f fun i => p i ᵥ* W := by
    funext p
    simp only [aroundParallelogram, add_vecMul]
  calc _ = (unif (Matrix (Fin 3) (Fin m) F)).ex fun A => (unif (Matrix (Fin m) ι F)).ex fun W =>
          aroundParallelogram f (A * W : Matrix (Fin 3) ι F) := by
        simp only [sum_coeff_pow_four, restricted]
        exact (unif (Matrix (Fin m) ι F)).ex_comm (unif (Matrix (Fin 3) (Fin m) F)) fun W A =>
          aroundParallelogram f (A * W : Matrix (Fin 3) ι F)
    _ ≤ (unif (Matrix (Fin 3) (Fin m) F)).ex fun A => ∑ χ, ‖coeff f χ‖ ^ 4 + B ^ 2 * if Reaches A 0 0 then 1 else 0 := by
        refine Law.ex_mono _ fun A => ?_
        split_ifs with dependent
        · exact Law.ex_le_const _ fun W => (aroundParallelogram_le bounded _).trans (by linarith)
        · have uniform : law (fun W : Matrix (Fin m) ι F => A * W) = unif (Matrix (Fin 3) ι F) :=
            law_of_surjective (addMonoidHomMulLeft A) fun V =>
              (exists_mul_eq_of_not_reaches dependent V).imp fun _ => And.left
          rw [mul_zero, add_zero, sum_coeff_pow_four]
          exact (ex_unif_comp uniform (aroundParallelogram f)).le
    _ ≤ _ := by
        rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pr_reaches_le 0 0) (sq_nonneg B))

/-- For a bounded function there is a short list such that, usually, every large coefficient of its restriction lies at the
hash of a member of the list. -/
theorem exists_list_of_large_coeffs {ψ : AddChar F ℂ} (primitive : ψ.IsPrimitive) {f : (ι → F) → ℂ}
    (bounded : ∀ x, ‖f x‖ ≤ 1) {μ δ : ℝ} (pos : 0 < μ) (le_one : μ ≤ 1) (large : 0 < δ) (m : ℕ) :
    ∃ Λ : Finset (ι → F), Λ.card ≤ 1 / μ ∧
      ((unif (Matrix (Fin m) ι F)).pr fun W => ∃ y, δ ≤ ‖coeff (fun a => f (a ᵥ* W)) (ψ.dot y)‖ ∧ ∀ z ∈ Λ, W *ᵥ z ≠ y) ≤
        (μ + (4 / μ) ^ 2 * (card F ^ 4 / card F ^ m)) / δ ^ 4 := by
  obtain ⟨Λ, rest, few, split, restBounded, moment⟩ := exists_large_coeffs bounded pos le_one
  choose vector vector_eq using (primitive.dot_bijective (ι := ι)).2
  refine ⟨Λ.image vector, (Nat.cast_le.2 Finset.card_image_le).trans few, ?_⟩
  -- By Markov's inequality, the restriction of `rest` usually has no large coefficient.
  have markov := (unif (Matrix (Fin m) ι F)).pr_ge_le (φ := fun W => ∑ χ, ‖coeff (fun a => rest (a ᵥ* W)) χ‖ ^ 4)
    (fun _ => by positivity) (pow_pos large 4)
  refine ((Law.pr_mono _ fun W ⟨y, big, new⟩ => ?_).trans markov).trans (div_le_div_of_nonneg_right
    ((ex_fourth_moment_le restBounded).trans (add_le_add moment le_rfl)) (by positivity))
  -- And a listed character contributes only to the coefficient at its own hash.
  have elsewhere (χ : AddChar (ι → F) ℂ) (mem : χ ∈ Λ) : coeff (fun a => χ (a ᵥ* W)) (ψ.dot y) = 0 := by
    have restricted (a : Fin m → F) : χ (a ᵥ* W) = ψ.dot (W *ᵥ vector χ) a := by
      rw [dot_apply, dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← dot_apply, vector_eq]
    simp only [restricted, coeff_addChar]
    exact ite_eq_right (primitive.dot_injective.ne (new _ (Finset.mem_image_of_mem _ mem)))
  rw [funext fun a => split (a ᵥ* W), coeff_add, coeff_sum,
    Finset.sum_eq_zero fun χ mem => by rw [coeff_const_mul, elsewhere χ mem, mul_zero], add_zero] at big
  exact (pow_le_pow_left₀ large.le big 4).trans (Finset.single_le_sum
    (f := fun χ => ‖coeff (fun a => rest (a ᵥ* W)) χ‖ ^ 4) (fun _ _ => by positivity) (Finset.mem_univ _))

end OneWayActions
