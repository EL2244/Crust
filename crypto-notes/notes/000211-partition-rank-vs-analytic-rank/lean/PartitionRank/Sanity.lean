import PartitionRank.Consequences.Phases
import PartitionRank.Examples.Ranks

/-!
# Tests of the definitions

In coordinates, the partition rank is Naslund's. A product splits the arguments into any two nonempty groups. The
hypotheses on polynomials can be met, the Gowers norm takes the expected value, and being a short sum of lower products
is a real restriction.
-/

namespace PartitionRank.Sanity

open MvPolynomial Matrix

open Finset in
/-- Naslund's definition: the array of coefficients is a sum of `m` terms, each a function of some of the indices times
a function of the others. -/
theorem isSumOfProducts_iff_array {ι K : Type} [DecidableEq ι] [Fintype ι] [Field K] {σ : ι → Type}
    [∀ i, Fintype (σ i)] (A : (∀ i, σ i) → K) (m : ℕ) :
    IsSumOfProducts (fun x : ∀ i, σ i → K => ∑ j, A j * ∏ i, x i (j i)) m ↔
      ∃ (S : Fin m → Finset ι) (f : ∀ t, (∀ i : S t, σ i) → K) (g : ∀ t, (∀ i : ↥(S t)ᶜ, σ i) → K),
        (∀ t, (S t).Nonempty ∧ (S t)ᶜ.Nonempty) ∧ ∀ j, A j = ∑ t, f t ((S t).restrict j) * g t ((S t)ᶜ.restrict j) := by
  classical
  constructor
  · rintro ⟨P, products, sum⟩
    choose S a b hS hS' eq using products
    refine ⟨S, fun t j => a t fun i => Pi.single (j i) 1, fun t j => b t fun i => Pi.single (j i) 1,
      fun t => ⟨hS t, hS' t⟩, fun j => ?_⟩
    have := sum fun i => Pi.single (j i) 1
    simp only [Pi.single_apply, Fintype.prod_ite_zero, prod_const_one, ← funext_iff, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true, eq] at this
    exact this
  · rintro ⟨S, f, g, nonempty, sum⟩
    let form {S : Finset ι} (f : (∀ i : S, σ i) → K) : MultilinearMap K (fun i : S => σ i → K) K :=
      ∑ j, f j • (MultilinearMap.mkPiAlgebra K S K).compLinearMap fun i => .proj (j i)
    refine ⟨fun t x => _, fun t => ⟨S t, form (f t), form (g t), (nonempty t).1, (nonempty t).2, fun _ => rfl⟩,
      fun x => ?_⟩
    simp only [sum, sum_mul]
    refine sum_comm.trans (sum_congr rfl fun t _ => ?_)
    let split : (∀ i, σ i) ≃ (∀ i : S t, σ i) × (∀ i : ↥(S t)ᶜ, σ i) :=
      ⟨fun j => ((S t).restrict j, (S t)ᶜ.restrict j),
        fun j i => if h : i ∈ S t then j.1 ⟨i, h⟩ else j.2 ⟨i, mem_compl.2 h⟩,
        fun j => by ext i; simp,
        fun j => Prod.ext (funext fun i => by simp) (funext fun i => by simp [mem_compl.1 i.2])⟩
    simp only [form, _root_.sum_apply, sum_mul_sum, ← Fintype.sum_prod_type', ← split.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    simp [split, restrict, prod_attach _ fun i => x i (j i), ← prod_mul_prod_compl (S t) fun i => x i (j i),
      mul_mul_mul_comm]

/-- A product may have two arguments in each factor: `⟨x, y⟩ ⟨z, w⟩` is a single product, in any dimension. -/
theorem two_inner_products (K : Type) [Field K] (n : ℕ) :
    IsSumOfProducts (fun x : Fin 4 → Fin n → K => (x 0 ⬝ᵥ x 1) * (x 2 ⬝ᵥ x 3)) 1 := by
  have argument (i) := IsMultilinearIn.argument (K := K) (V := fun _ : Fin 4 => Fin n → K) i
  refine ⟨fun _ => _, fun _ => isProduct_iff.2 ⟨{0} ∪ {1}, _, fun x => x 2 ⬝ᵥ x 3, by decide, by decide,
    (argument 0).dot (argument 1) (by decide), ?_, fun _ => rfl⟩, fun x => by simp⟩
  exact (show ({2} ∪ {3} : Finset (Fin 4)) = ({0} ∪ {1})ᶜ by decide) ▸ (argument 2).dot (argument 3) (by decide)

/-- With one argument there is no product, since neither group may be empty. -/
theorem no_trivial_split (K : Type) [Field K] (P : (Fin 1 → K) → K) : ¬IsProduct (V := fun _ : Fin 1 => K) P := by
  rintro ⟨S, -, -, hS, hS', -⟩
  revert S
  decide

/-- The hypotheses of Corollary 8.2 hold for `x² + y²` modulo `3`, which is a sum of two lower products and not of
one. -/
theorem sum_of_two_squares :
    let P : MvPolynomial (Fin 2) (ZMod 3) := X 0 * X 0 + X 1 * X 1
    2 < ringChar (ZMod 3) ∧ (∃ χ : AddChar (ZMod 3) ℂ, χ ≠ 1) ∧ P.totalDegree ≤ 2 ∧ homogeneousComponent 2 P = P ∧
      IsSumOfLowerProducts 2 P 2 ∧ ¬IsSumOfLowerProducts 2 P 1 := by
  intro P
  have homogeneous : P.IsHomogeneous 2 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 0)).add ((isHomogeneous_X _ 1).mul (isHomogeneous_X _ 1))
  refine ⟨by simp [ZMod.ringChar_zmod_n], exists_character _, homogeneous.totalDegree_le,
    by simp [homogeneousComponent_of_mem homogeneous],
    ⟨X, X, fun j => ⟨1, one_lt_two, 1, one_lt_two, rfl, isHomogeneous_X _ j, isHomogeneous_X _ j⟩, by simp [P]⟩, ?_⟩
  -- A linear form in two variables has a nonzero root, and `x² + y²` has none.
  rintro ⟨A, B, degrees, eq⟩
  obtain ⟨a, ha, b, hb, total, hA, -⟩ := degrees 0
  obtain rfl : a = 1 := by omega
  have only (x : Fin 2 → ZMod 3) : eval x (A 0) = 0 ↔ x = 0 := by
    refine ⟨fun zero => ?_, fun zero => by simpa [zero, constantCoeff_eq] using hA.coeff_eq_zero (d := 0) (by simp)⟩
    have : x 0 * x 0 + x 1 * x 1 = 0 := by simpa [P, zero] using congrArg (eval x) eq
    exact (by decide : ∀ x : Fin 2 → ZMod 3, x 0 * x 0 + x 1 * x 1 = 0 → x = 0) x this
  simpa [only] using char_dvd_card_solutions 3 (hA.totalDegree_le.trans_lt (by simp))

/-- For `x² + y²` modulo `3`, the fourth power of the `U²` norm is `3⁻²`. -/
theorem gowersNorm_two_squares (χ : AddChar (ZMod 3) ℂ) (hχ : χ ≠ 1) :
    gowersNorm 2 (fun x => χ (eval x (X 0 * X 0 + X 1 * X 1 : MvPolynomial (Fin 2) (ZMod 3)))) ^ 2 ^ 2 = 1 / 9 := by
  have rank : Matrix.rank (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 2 := rank_of_isUnit _ isUnit_one.neg
  have form := bilinear_ranks (ZMod 3) (fun _ => 2) (-1) (polarization 2 (X 0 * X 0 + X 1 * X 1)) fun x => by
    simp [polarization_succ, polarization, neg_mulVec, dotProduct, Fintype.linearCombination_apply, Fin.tail, coeff_one]
    generalize x 0 0 = a, x 0 1 = b, x 1 0 = c, x 1 1 = d
    revert a b c d
    decide
  rw [gowersNorm_pow_eq_bias le_rfl hχ sum_of_two_squares.2.2.1, ← rpow_neg_arank, form.2, rank]
  norm_num

end PartitionRank.Sanity
