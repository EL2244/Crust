import PartitionRank.Taylor.Jets
import Shared.Algebra.Polynomial.Taylor
import Shared.LinearAlgebra.Rank

/-!
# Interpolation on a grid

A polynomial of degree less than `B` in each variable is determined by its values on a grid of side `B`. It is also
determined by its values at `α + e`, for `α` in a grid of side `B/2`.
-/

noncomputable section

namespace PartitionRank

open Finset Function

variable {ι K : Type} [DecidableEq ι] [Field K]

/-- A polynomial of degree less than `2b` cannot have `b` double roots. -/
theorem eq_zero_of_double_roots {b : ℕ} {a : Fin b → K} (distinct : Injective a) (c : Fin (2 * b) → K)
    (value : ∀ l, ∑ j : Fin (2 * b), a l ^ j.1 * c j = 0)
    (slope : ∀ l, ∑ j : Fin (2 * b), j.1 * a l ^ (j.1 - 1) * c j = 0) : c = 0 := by
  classical
  let P : Polynomial K := ∑ j : Fin (2 * b), Polynomial.monomial j (c j)
  have : P = 0 := by
    by_contra ne
    have many := Polynomial.sum_le_natDegree_of_hasseDeriv_eq_zero ne (s := univ.image a) (m := fun _ => 2) <| by
      simp only [mem_image, mem_univ, true_and]
      rintro _ ⟨l, rfl⟩ k hk
      interval_cases k
      · simpa [P, Polynomial.eval_finsetSum, mul_comm] using value l
      · rw [Polynomial.hasseDeriv_one', ← slope l]
        simp only [P, map_sum, Polynomial.derivative_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        exact sum_congr rfl fun _ _ => by ring
    rw [sum_const, card_image_of_injective _ distinct, card_univ, Fintype.card_fin, smul_eq_mul] at many
    refine ne (Polynomial.leadingCoeff_eq_zero.1 ((Polynomial.finsetSum_coeff _ _ _).trans (sum_eq_zero fun j _ => ?_)))
    rw [Polynomial.coeff_monomial, ite_eq_right (by omega)]
  ext j
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using congrArg (·.coeff j) this

open MvPolynomial

variable [Fintype ι]

/-- A tensor product of injective maps is injective. For each variable `i` there are tests `t`, which give the value
`v i t j` to the power `j` and together detect every polynomial of degree less than `B`. Then the products of these
tests detect every polynomial of degree less than `B` in each variable. -/
theorem eq_zero_of_product_tests {τ : Type} [Fintype τ] {B : ℕ} {f : MvPolynomial ι K} (degree : ∀ i, f.degreeOf i < B)
    (v : ι → τ → ℕ → K) (detect : ∀ i (c : Fin B → K), (∀ t, ∑ j : Fin B, v i t j * c j = 0) → c = 0)
    (h : ∀ t : ι → τ, ∑ s ∈ f.support, f.coeff s * ∏ i, v i (t i) (s i) = 0) : f = 0 := by
  choose u hu using fun i => (Matrix.rank_eq_card_width_iff_exists_left_inverse
    (A := .of fun t (j : Fin B) => v i t j)).1 (Matrix.rank_eq_card_width_iff.2 fun c hc => detect i c (congrFun hc))
  have small {s} (hs : s ∈ f.support) (i) : s i < B := (monomial_le_degreeOf i hs).trans_lt (degree i)
  by_contra ne
  obtain ⟨r, hr⟩ := support_nonempty.2 ne
  -- A combination of the product tests reads off the coefficient of `r`.
  let weight (t : ι → τ) := ∏ i, u i ⟨r i, small hr i⟩ (t i)
  have dual (s) (hs : s ∈ f.support) : ∑ t, weight t * ∏ i, v i (t i) (s i) = if r = s then 1 else 0 := by
    have entry (i) : ∑ t, u i ⟨r i, small hr i⟩ t * v i t (s i) = if r i = s i then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ (hu i) ⟨r i, small hr i⟩ ⟨s i, small hs i⟩
    simp only [weight, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun i t => u i ⟨r i, small hr i⟩ t * v i t (s i)]
    simp [entry, prod_boole, Finsupp.ext_iff]
  refine mem_support_iff.1 hr ?_
  calc f.coeff r = ∑ s ∈ f.support, f.coeff s * ∑ t, weight t * ∏ i, v i (t i) (s i) := by
        rw [sum_congr rfl fun s hs => by rw [dual s hs]]
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, ite_eq_left hr]
    _ = ∑ t, weight t * ∑ s ∈ f.support, f.coeff s * ∏ i, v i (t i) (s i) := by
        simp only [mul_sum, mul_left_comm (weight _)]
        exact sum_comm
    _ = 0 := by simp [h]

/-- The map `f ↦ f(α + e)`. -/
def jetAt (α : ι → K) : MvPolynomial ι K →ₐ[K] Jet ι K := aeval fun i => algebraMap K _ (α i) + Jet.e i

omit [Fintype ι] in
theorem const_jetAt (α : ι → K) (f : MvPolynomial ι K) : Jet.const (jetAt α f) = aeval α f := by
  simp [jetAt, comp_aeval_apply]

/-- The coefficient of `e_S` in `f(α + e)` is the derivative of `f` in the variables of `S`. -/
theorem coeff_jetAt (α : ι → K) (f : MvPolynomial ι K) (S : Finset ι) : Jet.coeff S (jetAt α f) =
    ∑ s ∈ f.support, f.coeff s * ∏ i, if i ∈ S then s i * α i ^ (s i - 1) else α i ^ s i := by
  have power (i : ι) (n : ℕ) : (algebraMap K (Jet ι K) (α i) + Jet.e i) ^ n =
      (n * α i ^ (n - 1)) • Jet.e i + algebraMap K _ (α i ^ n) := by
    obtain _ | n := n
    · simp
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, Nat.add_sub_cancel]
    induction n with
    | zero => simp [add_comm]
    | succ n ih =>
      rw [pow_succ, ih]
      push_cast
      linear_combination (n + 1) * algebraMap K (Jet ι K) (α i) ^ n * Jet.e_sq (K := K) i
  simp only [jetAt, aeval_def, eval₂_eq', power, ← Algebra.smul_def, map_sum, map_smul, smul_eq_mul,
    Jet.coeff_prod_linear]

/-- Evaluation by `φ` on any grid of side `b` determines the polynomials of degree less than `B` in each variable. -/
def Interpolates {A : Type} [CommRing A] [Algebra K A] (φ : (ι → K) → MvPolynomial ι K →ₐ[K] A) (b B : ℕ) : Prop :=
  ∀ f : MvPolynomial ι K, (∀ i, f.degreeOf i < B) → ∀ a : ι → Fin b → K, (∀ i, Injective (a i)) →
    (∀ l : ι → Fin b, φ (fun i => a i (l i)) f = 0) → f = 0

theorem interpolates_aeval (B : ℕ) : Interpolates (fun α : ι → K => aeval α) B B := by
  classical
  intro f degree a distinct h
  refine eq_zero_of_eval_zero_at_prod_finset f (fun i => univ.image (a i))
    (fun i => by simpa [card_image_of_injective _ (distinct i)] using degree i) fun x hx => ?_
  choose l _ hl using fun i => mem_image.1 (hx i)
  simpa only [hl, aeval_eq_eval] using h l

theorem interpolates_jetAt (b : ℕ) : Interpolates (jetAt (ι := ι) (K := K)) b (2 * b) := by
  intro f degree a distinct h
  refine eq_zero_of_product_tests degree (τ := Fin b × Bool)
    (fun i t j => if t.2 then j * a i t.1 ^ (j - 1) else a i t.1 ^ j)
    (fun i c hc => eq_zero_of_double_roots (distinct i) c (fun l => hc (l, false)) fun l => hc (l, true)) fun t => ?_
  simpa [coeff_jetAt] using congrArg (Jet.coeff (univ.filter fun i => (t i).2)) (h fun i => (t i).1)

end PartitionRank
