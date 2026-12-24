import OwnKey.Attacks.Subfield.Relation
import Shared.Algebra.Fields.Trace

/-! # On a subfield, a bit of 1/(x + k) has a relation of low degree

Let K be a subfield of index d in F, let k lie outside K, and let x range over K. An affine bit of 1/(x + k) is then the
trace of a fraction A(x)/B(x) of degree at most d over K. If K has e² elements, the trace splits into two halves, and
clearing the denominator in one half costs only a factor e + 1 in the degree. -/

noncomputable section
namespace OwnKey
open Complexity Finset Module Polynomial

variable {K F : Type} [Field K] [Fintype K] [Algebra F2 K] [Field F] [Algebra K F] {t d : ℕ}

variable (K) in
/-- Every linear form on K is a trace. Apply this to each coefficient of a polynomial over F. -/
private theorem trace_of_polynomial (ℓ : F →+ F2) (Q : F[X]) : ∃ A : K[X], A.natDegree ≤ Q.natDegree ∧
    ∀ x w : K, ℓ (w • Q.eval (algebraMap K F x)) = Algebra.trace F2 K (A.eval x * w) := by
  have coefficient (i : ℕ) : ∃ a : K, ∀ w : K, ℓ (w • Q.coeff i) = Algebra.trace F2 K (a * w) :=
    FiniteField.exists_forall_eq_trace_mul <| F2.linearMap <| .mk' (fun w : K => ℓ (w • Q.coeff i)) fun _ _ => by
      simp only [add_smul, map_add]
  choose a trace using coefficient
  refine ⟨∑ i ∈ range (Q.natDegree + 1), C (a i) * X ^ i, natDegree_sum_le_of_forall_le _ _ fun i below =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.1 below)), fun x w => ?_⟩
  rw [eval_eq_sum_range (p := Q), eval_finsetSum, Finset.smul_sum, Finset.sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_assoc, ← trace]
  refine congrArg ℓ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
  ring

variable (K) in
/-- An affine bit of 1/(x + k) is the trace of a fraction. The denominator is the minimal polynomial of -k over K. -/
theorem inverse_bit_is_trace_of_fraction [Fintype F] (ℓ : F →+ F2) (b : F2) {k : F}
    (outside : ∀ x, k ≠ algebraMap K F x) :
    ∃ A B : K[X], A.natDegree ≤ finrank K F ∧ B.natDegree ≤ finrank K F ∧ (∀ x, B.eval x ≠ 0) ∧
      ∀ x, ℓ (algebraMap K F x + k)⁻¹ + b = Algebra.trace F2 K (A.eval x / B.eval x) := by
  let B := minpoly K (-k)
  let Q := minpolyDiv K (-k)
  have defined (x : K) : B.eval x ≠ 0 := fun root =>
    outside (-x) (by rw [map_neg, minpoly.root (.of_finite K (-k)) root, neg_neg])
  have B_degree : B.natDegree ≤ finrank K F := minpoly.natDegree_le _
  have Q_degree : Q.natDegree < B.natDegree := natDegree_minpolyDiv_lt (.of_finite K _)
  obtain ⟨A, A_degree, trace⟩ := trace_of_polynomial K ℓ Q
  obtain ⟨c, rfl⟩ := Algebra.trace_surjective F2 K b
  refine ⟨A + C c * B, B, natDegree_add_le_of_degree_le (by omega) ((natDegree_C_mul_le ..).trans B_degree), B_degree,
    defined, fun x => ?_⟩
  have value : algebraMap K F (B.eval x) = (algebraMap K F x + k) * Q.eval (algebraMap K F x) := by
    rw [← eval_map_apply, ← minpolyDiv_spec, eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add, mul_comm]
  have inverse : (algebraMap K F x + k)⁻¹ = (B.eval x)⁻¹ • Q.eval (algebraMap K F x) := inv_eq_of_mul_eq_one_right <| by
    rw [Algebra.smul_def, mul_left_comm, ← value, ← map_mul, inv_mul_cancel₀ (defined x), map_one]
  rw [inverse, trace, ← map_add, eval_add, eval_mul, eval_C, add_div, mul_div_cancel_right₀ _ (defined x),
    div_eq_mul_inv]

/-- The first half of the trace, τ(w) = w + w² + ⋯ + w^(e/2), where e = 2^t. -/
def halfTrace (t : ℕ) (w : K) : K := ∑ i ∈ range t, w ^ 2 ^ i

/-- In a field of e² elements, the trace of w is τ(w) + τ(w)^e. -/
theorem trace_eq_two_halves (square : finrank F2 K = t + t) (w : K) :
    algebraMap F2 K (Algebra.trace F2 K w) = halfTrace t w + halfTrace t w ^ 2 ^ t := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  rw [FiniteField.algebraMap_trace_eq_sum_pow, square, Nat.card_zmod, sum_range_add, halfTrace, sum_pow_char_pow]
  simp only [← pow_mul, pow_add, mul_comm]

/-- The trace of a fraction A/B has a relation with g = B^(e + 1) and h = g τ(A/B). -/
theorem hasPolynomialRelation_of_trace_of_fraction (square : finrank F2 K = t + t) {A B : K[X]}
    (A_degree : A.natDegree ≤ d) (B_degree : B.natDegree ≤ d) (defined : ∀ x, B.eval x ≠ 0) :
    HasPolynomialRelation (2 ^ t) ((2 ^ t + 1) * d + 1) fun x => Algebra.trace F2 K (A.eval x / B.eval x) := by
  have nonzero : B ≠ 0 := fun zero => defined 0 (by rw [zero, eval_zero])
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  let h := ∑ i ∈ range t, A ^ 2 ^ i * B ^ (2 ^ t - 2 ^ i + 1)
  have exponents {i : ℕ} (below : i ∈ range t) : 2 ^ i + (2 ^ t - 2 ^ i + 1) = 2 ^ t + 1 := by
    rw [← add_assoc, Nat.add_sub_cancel' (Nat.pow_le_pow_right two_pos (mem_range.1 below).le)]
  have h_degree : h.natDegree ≤ (2 ^ t + 1) * d := natDegree_sum_le_of_forall_le _ _ fun i below => by
    rw [← exponents below, add_mul]
    exact natDegree_mul_le_of_le (natDegree_pow_le_of_le _ A_degree) (natDegree_pow_le_of_le _ B_degree)
  have h_value (x : K) : h.eval x = B.eval x ^ (2 ^ t + 1) * halfTrace t (A.eval x / B.eval x) := by
    rw [eval_finsetSum, halfTrace, Finset.mul_sum]
    refine sum_congr rfl fun i below => ?_
    have := defined x
    rw [eval_mul, eval_pow, eval_pow, ← exponents below, pow_add _ (2 ^ i), div_pow]
    field_simp
  -- The values of g are fixed by the e-th power, since K has e² elements.
  have fixed (w : K) : (w ^ (2 ^ t + 1)) ^ 2 ^ t = w ^ (2 ^ t + 1) := by
    have frobenius := FiniteField.pow_card_pow_finrank F2 K w
    rw [square, ZMod.card, pow_add] at frobenius
    rw [← pow_mul, add_mul, pow_add, frobenius, one_mul, pow_succ']
  have conjugate (x : K) : (h.map (iterateFrobenius K 2 t)).eval (x ^ 2 ^ t) = h.eval x ^ 2 ^ t :=
    eval_map_apply (iterateFrobenius K 2 t) x
  refine ⟨⟨B ^ (2 ^ t + 1), mem_degreeLT_succ.2 (natDegree_pow_le_of_le _ B_degree)⟩, ⟨h, mem_degreeLT_succ.2 h_degree⟩,
    ⟨h.map (iterateFrobenius K 2 t), mem_degreeLT_succ.2 (natDegree_map_le.trans h_degree)⟩,
    fun zero => pow_ne_zero _ nonzero (congrArg Subtype.val zero), fun x => ?_⟩
  simp only [conjugate, h_value, eval_pow, mul_pow, fixed, trace_eq_two_halves square, mul_add]

end OwnKey
