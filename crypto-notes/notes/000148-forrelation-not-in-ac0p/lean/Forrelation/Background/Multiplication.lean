import Forrelation.Background.Subcubes
import Shared.Algebra.MvPolynomial.Functions

/-!
# Multiplication by a polynomial, in the basis of monomials (Lemma 9.5)

A point `T` of the cube stands for the monomial that is the product of the variables with `T i = true`. Multiplication by a
polynomial of degree `d` adds at most `d` variables to a monomial and removes none, so its matrix is confined to a band.
-/

noncomputable section
namespace Forrelation
open Finset Function Matrix

variable {K ι : Type} [Field K]

/-- A change of base point preserves the degree. Bits are added modulo 2, so `translate b P` is `x ↦ P(x ⊕ b)`. -/
theorem degree_translate {P : (ι → Bool) → K} {d : ℕ} (hP : HasCubeDegreeLE P d) (b : ι → Bool) :
    HasCubeDegreeLE (translate b P) d :=
  hP.comp_affine (g := (· - b)) fun i => hasCubeDegreeLE_comp_apply (fun a => if a ^^ b i then (1 : K) else 0) i

variable [Fintype ι]

/-- The number of variables of a monomial. -/
def size (T : ι → Bool) : ℕ := #{i | T i = true}

theorem size_mono {T T' : ι → Bool} (le : T ≤ T') : size T ≤ size T' := card_le_card (monotone_filter_right _ fun i _ => le i)

theorem size_lt {T T' : ι → Bool} (le : T ≤ T') (ne : T ≠ T') : size T < size T' :=
  card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨monotone_filter_right _ fun i _ => le i, fun e =>
    ne (funext fun i => by simpa using Finset.ext_iff.1 e i)⟩)

theorem pow_size (q : ℝ) (T : ι → Bool) : q ^ size T = ∏ i, if T i then q else 1 := by
  rw [← prod_filter, prod_const, size]

variable (K ι) in
/-- The value at the point `x` of the monomial `T`. This matrix turns coefficients into values. -/
def zeta : Matrix (ι → Bool) (ι → Bool) K := of fun x T => ∏ i, if T i then cubePoint x i else 1

variable (K ι) in
/-- The inverse matrix, which turns values into coefficients. -/
def moebius : Matrix (ι → Bool) (ι → Bool) K :=
  of fun T x => ∏ i, if T i then (if x i then 1 else -1) else (if x i then 0 else 1)

theorem zeta_of_le {x T : ι → Bool} (le : T ≤ x) : zeta K ι x T = 1 :=
  prod_eq_one fun i _ => ite_eq_right_iff.2 fun mem => ite_eq_left (le i mem)

theorem le_of_zeta_ne_zero {x T : ι → Bool} (ne : zeta K ι x T ≠ 0) : T ≤ x := fun i mem => by
  simpa [mem, cubePoint] using prod_ne_zero_iff.1 ne i (mem_univ i)

theorem le_of_moebius_ne_zero {x T : ι → Bool} (ne : moebius K ι T x ≠ 0) : x ≤ T := fun i mem => by
  simpa [mem] using prod_ne_zero_iff.1 ne i (mem_univ i)

variable [DecidableEq ι]

theorem moebius_mul_zeta : moebius K ι * zeta K ι = 1 := by
  ext T' T
  have product := Fintype.prod_sum fun i (a : Bool) =>
    (if T' i then (if a then 1 else -1) else (if a then 0 else 1) : K) * if T i then (if a then 1 else 0) else 1
  simp only [prod_mul_distrib] at product
  calc _ = ∏ i, if T' i = T i then (1 : K) else 0 :=
        product.symm.trans (prod_congr rfl fun i _ => by cases T' i <;> cases T i <;> simp)
    _ = _ := by simp [prod_boole, Matrix.one_apply, funext_iff]

theorem zeta_mul_moebius : zeta K ι * moebius K ι = 1 := mul_eq_one_comm.1 moebius_mul_zeta

/-- The matrix of multiplication by `P`. -/
def multiplication (P : (ι → Bool) → K) : Matrix (ι → Bool) (ι → Bool) K := moebius K ι * (diagonal P * zeta K ι)

theorem multiplication_apply (P : (ι → Bool) → K) (T' T : ι → Bool) :
    multiplication P T' T = ∑ x, moebius K ι T' x * (P x * zeta K ι x T) := by
  rw [multiplication, Matrix.mul_apply]
  simp only [diagonal_mul]

theorem zeta_mul_multiplication (P : (ι → Bool) → K) : zeta K ι * multiplication P = diagonal P * zeta K ι := by
  rw [multiplication, ← Matrix.mul_assoc, zeta_mul_moebius, Matrix.one_mul]

theorem zeta_update (x T : ι → Bool) (i : ι) : zeta K ι x (update T i true) = cubePoint x i * zeta K ι x T := by
  simp only [zeta, of_apply, ← mul_prod_erase univ _ (mem_univ i), ← mul_assoc]
  refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
  by_cases mem : x i <;> simp [cubePoint, mem]

theorem size_update_le (T : ι → Bool) (i : ι) : size (update T i true) ≤ size T + 1 :=
  (card_le_card fun j => by by_cases e : j = i <;> simp [e]).trans (card_insert_le i _)

/-- **Lemma 9.5.** -/
theorem multiplication_band {P : (ι → Bool) → K} {d : ℕ} (hP : HasCubeDegreeLE P d) {T' T : ι → Bool}
    (ne : multiplication P T' T ≠ 0) : T ≤ T' ∧ size T' ≤ size T + d := by
  induction hP using HasDegreeLEIn.induction generalizing T with
  | const a d =>
    simp only [multiplication_apply, mul_left_comm _ a, ← mul_sum, ← Matrix.mul_apply, moebius_mul_zeta] at ne
    obtain rfl : T' = T := by_contra fun h => ne (by simp [h])
    exact ⟨le_rfl, Nat.le_add_right _ _⟩
  | add f g d _ _ hf hg =>
    simp only [multiplication_apply, add_mul, mul_add, sum_add_distrib] at ne hf hg
    by_cases zero : ∑ x, moebius K ι T' x * (f x * zeta K ι x T) = 0
    exacts [hg (by rwa [zero, zero_add] at ne), hf zero]
  | mul_coord f d i _ hf =>
    obtain ⟨le, near⟩ := hf (T := update T i true) (by simpa only [multiplication_apply, zeta_update, mul_assoc] using ne)
    exact ⟨le_trans (fun j => by by_cases e : j = i <;> simp [e]) le, by have := size_update_le T i; omega⟩

end Forrelation
