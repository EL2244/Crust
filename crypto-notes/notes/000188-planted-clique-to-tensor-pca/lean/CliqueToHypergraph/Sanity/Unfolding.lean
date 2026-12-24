import CliqueToHypergraph.Sanity.Numerals
import CliqueToHypergraph.Tensor.Digits
import Shared.LinearAlgebra.GrowthTactic

/-!
# Tensor unfolding works just above the strength `n ^ (P / 4)`

Arrange the tensor as an `n × n ^ (P - 1)` matrix `A`. Then `A Aᵀ - n ^ (P - 1) I` is `λ² x xᵀ` plus noise of norm about
`n ^ (P / 2)`, up to a logarithm. At the strength `λ = n ^ (P / 4 + δ)`, a constant number of steps of the power method
finds `x`. So the conclusion of Theorem 1.3 fails at every exponent above `P / 4`.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset Matrix MeasureTheory

namespace Unfolding

variable {n k : ℕ} {κ : Type} [Fintype κ]

/-! ## Lengths -/

/-- The Euclidean length. -/
def length (y : κ → ℝ) : ℝ := ‖WithLp.toLp 2 y‖

theorem length_nonneg (y : κ → ℝ) : 0 ≤ length y := norm_nonneg _

theorem length_sq (y : κ → ℝ) : length y ^ 2 = y ⬝ᵥ y := by
  rw [length, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]

theorem length_add_le (y z : κ → ℝ) : length (y + z) ≤ length y + length z := norm_add_le (WithLp.toLp 2 y) (WithLp.toLp 2 z)

theorem length_smul (c : ℝ) (y : κ → ℝ) : length (c • y) = |c| * length y := norm_smul c (WithLp.toLp 2 y)

theorem abs_dotProduct_le (y z : κ → ℝ) : |y ⬝ᵥ z| ≤ length y * length z := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 z) (WithLp.toLp 2 y)
  rwa [EuclideanSpace.inner_toLp_toLp, star_trivial, mul_comm] at this

theorem length_unit {x : κ → ℝ} (unit : x ⬝ᵥ x = 1) : length x = 1 :=
  (pow_eq_one_iff_of_nonneg (length_nonneg x) two_ne_zero).1 ((length_sq x).trans unit)

theorem abs_le_length (y : κ → ℝ) (i : κ) : |y i| ≤ length y :=
  abs_le_of_sq_le_sq' ((length_sq y).symm ▸ (sq (y i)).trans_le
    (single_le_sum (f := fun u => y u * y u) (fun u _ => mul_self_nonneg (y u)) (mem_univ i))) (length_nonneg y) |> abs_le.2

theorem length_sum_le {ι : Type} (s : Finset ι) (f : ι → κ → ℝ) : length (∑ i ∈ s, f i) ≤ ∑ i ∈ s, length (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [length]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (length_add_le _ _).trans (by linarith)

theorem length_le_of_abs_le {y : κ → ℝ} {e : ℝ} (small : ∀ i, |y i| ≤ e) : length y ≤ Fintype.card κ * e := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' y]
  refine (length_sum_le _ _).trans ((sum_le_sum (g := fun _ => e) fun i _ => ?_).trans_eq (by simp))
  rw [length_smul, length_unit (by simp), mul_one]
  exact small i

/-! ## Powers of a matrix that is close to rank one -/

/-- The matrix `M` is `L x xᵀ` plus a matrix of norm at most `B`. -/
def Near (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (L B : ℝ) : Prop :=
  ∀ y, length (M *ᵥ y - (L * x ⬝ᵥ y) • x) ≤ B * length y

/-- The column `u` of `M ^ j`. -/
def column (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (u : Fin n) : Fin n → ℝ := M ^ j *ᵥ Pi.single u 1

theorem column_zero (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) : column M 0 u = Pi.single u 1 := by
  rw [column, pow_zero, one_mulVec]

theorem column_succ (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (u : Fin n) : column M (j + 1) u = M *ᵥ column M j u := by
  rw [column, column, pow_succ', mulVec_mulVec]

/-- One more multiplication by `M` stretches the column by much more than the noise can. -/
def Grows (B : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (u : Fin n) : Prop :=
  1 ≤ column M (j + 1) u ⬝ᵥ column M (j + 1) u ∧
    (40 * B) ^ 2 * column M j u ⬝ᵥ column M j u ≤ column M (j + 1) u ⬝ᵥ column M (j + 1) u

variable {M : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {L B : ℝ}

theorem grows_iff (hB : 0 ≤ B) {j : ℕ} {u : Fin n} : Grows B M j u ↔
    1 ≤ length (column M (j + 1) u) ∧ 40 * B * length (column M j u) ≤ length (column M (j + 1) u) := by
  rw [Grows, ← length_sq, ← length_sq, ← mul_pow, one_le_sq_iff₀ (length_nonneg _),
    sq_le_sq₀ (mul_nonneg (by linarith) (length_nonneg _)) (length_nonneg _)]

theorem Near.length_mulVec_le (near : Near M x L B) (unit : x ⬝ᵥ x = 1) (hL : 0 ≤ L) (y : Fin n → ℝ) :
    length (M *ᵥ y) ≤ L * |x ⬝ᵥ y| + B * length y := by
  have := length_add_le ((L * x ⬝ᵥ y) • x) (M *ᵥ y - (L * x ⬝ᵥ y) • x)
  rw [add_sub_cancel, length_smul, length_unit unit, abs_mul, abs_of_nonneg hL] at this
  linarith [near y]

theorem Near.length_column_le (near : Near M x L B) (unit : x ⬝ᵥ x = 1) (hL : 0 ≤ L) (hB : 0 ≤ B) (j : ℕ) (u : Fin n) :
    length (column M j u) ≤ (L + B) ^ j := by
  induction j with
  | zero => exact (length_unit (by simp [column_zero])).trans_le (by simp)
  | succ j ih =>
    have := abs_dotProduct_le x (column M j u)
    rw [length_unit unit, one_mul] at this
    rw [column_succ, pow_succ']
    refine (near.length_mulVec_le unit hL _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (this.trans ih) hL, mul_le_mul_of_nonneg_left ih hB]

theorem Near.le_pow (near : Near M x L B) (unit : x ⬝ᵥ x = 1) (hB : 0 ≤ B) (gap : 6 * B ≤ L) (j : ℕ) :
    (L / 2) ^ j ≤ x ⬝ᵥ M ^ j *ᵥ x ∧ length (M ^ j *ᵥ x) ≤ 2 * x ⬝ᵥ M ^ j *ᵥ x := by
  induction j with
  | zero => simp [unit, length_unit unit]
  | succ j ih =>
    rw [pow_succ' M, ← mulVec_mulVec, pow_succ']
    generalize M ^ j *ᵥ x = y at *
    have hL : 0 ≤ L := by linarith
    have pos : 0 ≤ x ⬝ᵥ y := le_trans (by positivity) ih.1
    have along := (abs_le.1 ((abs_dotProduct_le x (M *ᵥ y - (L * x ⬝ᵥ y) • x)).trans
      (mul_le_mul_of_nonneg_left (near y) (length_nonneg x)))).1
    rw [length_unit unit, dotProduct_sub, dotProduct_smul, unit, smul_eq_mul] at along
    have short := near.length_mulVec_le unit hL y
    rw [abs_of_nonneg pos] at short
    have h₁ := mul_le_mul_of_nonneg_left ih.2 hB
    have h₂ := mul_le_mul_of_nonneg_right gap pos
    have h₃ := mul_le_mul_of_nonneg_left ih.1 hL
    have h₄ := mul_nonneg hB pos
    exact ⟨by linarith, by linarith⟩

/-- Some column grows at some step, or else `M ^ k` could not stretch `x` as it does. -/
theorem Near.exists_grows (near : Near M x L B) (unit : x ⬝ᵥ x = 1) (one : 1 ≤ 40 * B) (gap : 6 * B ≤ L)
    (steps : n * (40 * B) ^ k < (L / 2) ^ k) : ∃ i : Fin k × Fin n, Grows B M i.1 i.2 := by
  have hB : 0 ≤ B := by linarith
  by_contra none
  have short (u : Fin n) (j : ℕ) (hj : j ≤ k) : length (column M j u) ≤ (40 * B) ^ j := by
    induction j with
    | zero => exact (length_unit (by simp [column_zero])).trans_le (by simp)
    | succ j ih =>
      by_contra long
      refine none ⟨(⟨j, hj⟩, u), (grows_iff hB).2 ⟨(one_le_pow₀ one).trans (not_le.1 long).le, le_trans ?_ (not_le.1 long).le⟩⟩
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
  have long := (near.le_pow unit hB gap k).1.trans ((le_abs_self _).trans (abs_dotProduct_le _ _))
  rw [length_unit unit, one_mul] at long
  have split : M ^ k *ᵥ x = ∑ u, x u • column M k u := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [column, mulVec_sum, mulVec_smul]
  refine (steps.trans_le (long.trans ?_)).false
  rw [split]
  refine (length_sum_le _ _).trans ((sum_le_sum (g := fun _ => (40 * B) ^ k) fun u _ => ?_).trans_eq (by simp))
  rw [length_smul]
  exact (mul_le_of_le_one_left (length_nonneg _) ((abs_le_length x u).trans_eq (length_unit unit))).trans (short u k le_rfl)

/-- A column that grows points along `x`. -/
theorem Near.overlaps (near : Near M x L B) (unit : x ⬝ᵥ x = 1) (hB : 0 ≤ B) {j : ℕ} {u : Fin n} (grows : Grows B M j u)
    {z : Fin n → ℝ} {e : ℝ} (close : ∀ v, |z v - column M (j + 1) u v| ≤ e) (small : n * e ≤ 0.01) : Overlaps x z := by
  obtain ⟨long, longer⟩ := (grows_iff hB).1 grows
  have rounding : length (z - column M (j + 1) u) ≤ 0.01 := (length_le_of_abs_le close).trans (by simpa using small)
  have noise := near (column M j u)
  rw [← column_succ] at noise
  generalize column M (j + 1) u = y at *
  generalize L * x ⬝ᵥ column M j u = c at *
  have off := length_add_le (z - y) (y - c • x)
  have h₁ := length_add_le (c • x) (z - c • x)
  have h₂ := length_add_le z ((-1 : ℝ) • (z - y))
  have h₃ := abs_dotProduct_le x (z - c • x)
  rw [sub_add_sub_cancel] at off
  rw [add_sub_cancel, length_smul, length_unit unit] at h₁
  rw [length_smul, neg_one_smul, neg_sub, add_sub_cancel, abs_neg, abs_one] at h₂
  rw [length_unit unit, dotProduct_sub, dotProduct_smul, unit, smul_eq_mul, mul_one, abs_sub_comm] at h₃
  have h₄ := abs_sub_abs_le_abs_sub c (x ⬝ᵥ z)
  refine ⟨fun zero => ?_, show 0.9 * length z ≤ _ by linarith⟩
  rw [show length z = 0 by simp [zero, length]] at h₂
  linarith

/-- For a symmetric matrix, it is enough to bound the quadratic form on unit vectors. -/
theorem near_of_quadratic (symm : Mᵀ = M) (hB : 0 ≤ B) (bound : ∀ y, y ⬝ᵥ y = 1 → |y ⬝ᵥ M *ᵥ y - L * (x ⬝ᵥ y) ^ 2| ≤ B) :
    Near M x L B := by
  have all (y : Fin n → ℝ) : |y ⬝ᵥ M *ᵥ y - L * (x ⬝ᵥ y) ^ 2| ≤ B * y ⬝ᵥ y := by
    obtain zero | pos := (length_nonneg y).eq_or_lt
    · obtain rfl : y = 0 := funext fun v => abs_nonpos_iff.1 ((abs_le_length y v).trans zero.ge)
      simp
    have := bound ((length y)⁻¹ • y) (by
      rw [← length_sq, length_smul, abs_of_pos (inv_pos.2 pos), inv_mul_cancel₀ pos.ne', one_pow])
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at this
    rw [← length_sq, ← div_le_iff₀ (by positivity), ← abs_of_pos (a := length y ^ 2) (by positivity), ← abs_div]
    refine le_of_eq_of_le (congrArg _ ?_) this
    field_simp
  intro y
  generalize he : M *ᵥ y - (L * x ⬝ᵥ y) • x = e
  have swap : y ⬝ᵥ M *ᵥ e = e ⬝ᵥ M *ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, symm, dotProduct_comm]
  have self : e ⬝ᵥ M *ᵥ y - L * (x ⬝ᵥ e * x ⬝ᵥ y) = length e ^ 2 := by
    rw [length_sq]
    conv_rhs => rhs; rw [← he]
    rw [dotProduct_sub, dotProduct_smul, dotProduct_comm e x, smul_eq_mul]
    ring
  have plus := (abs_le.1 (all (length y • e + length e • y))).2
  have minus := (abs_le.1 (all (length y • e - length e • y))).1
  simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, swap, ← length_sq] at plus minus
  have key : length y * length e * length e ^ 2 ≤ length y * length e * (B * length y * length e) := by
    rw [← self]
    nlinarith
  obtain zero | pos := (length_nonneg y).eq_or_lt
  · obtain rfl : y = 0 := funext fun v => abs_nonpos_iff.1 ((abs_le_length y v).trans zero.ge)
    simp [← he, length]
  obtain zero' | pos' := (length_nonneg e).eq_or_lt
  · exact zero'.ge.trans (by positivity)
  exact le_of_mul_le_mul_right ((sq _).ge.trans (le_of_mul_le_mul_left key (by positivity))) pos'

/-! ## The noise -/

/-- The combination of the rows of `A` with the coefficients `y`. -/
def combine (A : Fin n → κ → ℝ) (y : Fin n → ℝ) (J : κ) : ℝ := ∑ a, y a * A a J

theorem chiSquare_tail {s : ℝ} (nonneg : 0 ≤ s) (small : s ≤ 1 / 2) :
    (stdGaussian κ).real {h | s * Fintype.card κ < |h ⬝ᵥ h - Fintype.card κ|}
      ≤ 2 * Real.exp (-(Fintype.card κ * s ^ 2) / 8) := by
  have up : Real.log (1 + s) ≤ s - s ^ 2 / 4 := (Real.log_le_iff_le_exp (by linarith)).2 <|
    le_trans (by nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) (sub_nonneg.2 small), sq_nonneg (s ^ 2)])
      (Real.quadratic_le_exp_of_nonneg (by nlinarith))
  have down : Real.log (1 - s) ≤ -s - s ^ 2 / 4 := by
    have pos : 0 < 1 - s := by linarith
    have := Real.le_log_one_add_of_nonneg (x := s / (1 - s)) (by positivity)
    rw [show 1 + s / (1 - s) = (1 - s)⁻¹ by field_simp; ring, Real.log_inv,
      show 2 * (s / (1 - s)) / (s / (1 - s) + 2) = 2 * s / (2 - s) by
        rw [div_eq_div_iff (by positivity) (by linarith)]; field_simp; ring,
      div_le_iff₀ (by linarith)] at this
    refine le_of_mul_le_mul_right ?_ (show 0 < 2 - s by linarith)
    nlinarith [mul_nonneg nonneg (sq_nonneg s), sq_nonneg s]
  have high := stdGaussian_sq_ge_le (ι := κ) (r := 1 + s) (by linarith)
  have low := stdGaussian_sq_le_le (ι := κ) (r := 1 - s) (by linarith) (by linarith)
  have card : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  refine (measureReal_mono fun h far => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (high.trans ?_) (low.trans ?_)).trans_eq (two_mul _).symm))
  · simp only [Set.mem_union, Set.mem_ofPred_eq, lt_abs] at far ⊢
    exact far.imp (fun _ => by linarith) fun _ => by linarith
  all_goals rw [Real.exp_le_exp]
  · nlinarith [mul_le_mul_of_nonneg_left up card]
  · nlinarith [mul_le_mul_of_nonneg_left down card]

/-- A fixed combination of the rows of a Gaussian matrix has the expected length, and is nearly orthogonal to `X`. -/
theorem combine_tail {s t : ℝ} (nonneg : 0 ≤ s) (small : s ≤ 1 / 2) (ht : 0 ≤ t) {X : κ → ℝ} (unit : X ⬝ᵥ X = 1)
    (y : Fin n → ℝ) : (stdGaussian (Fin n × κ)).real {G |
      s * Fintype.card κ * y ⬝ᵥ y < |combine G.curry y ⬝ᵥ combine G.curry y - Fintype.card κ * y ⬝ᵥ y|
        ∨ t * length y < |X ⬝ᵥ combine G.curry y|}
      ≤ 2 * Real.exp (-(Fintype.card κ * s ^ 2) / 8) + Real.exp (-t ^ 2 / 2) := by
  classical
  obtain zero | pos := (length_nonneg y).eq_or_lt
  · obtain rfl : y = 0 := funext fun v => abs_nonpos_iff.1 ((abs_le_length y v).trans zero.ge)
    have (G : Fin n × κ → ℝ) : combine G.curry 0 = 0 := funext fun J => by simp [combine]
    simp only [this, ← zero]
    simp
    positivity
  let Φ : Matrix κ (Fin n × κ) ℝ := .of fun J p => if p.2 = J then y p.1 / length y else 0
  have rows : Φ * Φᵀ = 1 := Matrix.ext fun J J' => by
    simp only [Φ, mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type, one_apply, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
    split_ifs
    · simp only [div_mul_div_comm, ← sum_div]
      exact (div_eq_one_iff_eq (by positivity)).2 ((length_sq y).symm.trans (sq _))
    · simp
  have scaled (G : Fin n × κ → ℝ) : combine G.curry y = length y • Φ *ᵥ G := funext fun J => by
    simp only [Φ, combine, Pi.smul_apply, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true, smul_eq_mul, mul_sum, Function.curry]
    exact sum_congr rfl fun a _ => by field_simp
  have event : MeasurableSet ({h : κ → ℝ | s * Fintype.card κ < |h ⬝ᵥ h - Fintype.card κ|} ∪ {h | t * 1 ≤ |X ⬝ᵥ h|}) :=
    .union (by measurable_set) (by measurable_set)
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add (chiSquare_tail nonneg small)
    (stdGaussian_abs_dotProduct_ge_le one_pos (unit.trans_le (by norm_num)) ht)))
  rw [← stdGaussian_map_mulVec rows, map_measureReal_apply (by fun_prop) event]
  refine measureReal_mono fun G hG => ?_
  simp only [Set.mem_ofPred_eq, scaled, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← length_sq y] at hG
  refine hG.imp (fun far => ?_) fun far => ?_
  · refine lt_of_mul_lt_mul_right (far.trans_eq ?_) (sq_nonneg (length y))
    rw [← abs_of_nonneg (sq_nonneg (length y)), ← abs_mul, abs_of_nonneg (sq_nonneg (length y))]
    congr 1
    ring
  · rw [abs_mul, abs_of_pos pos, mul_comm t] at far
    exact (mul_one t).trans_le (lt_of_mul_lt_mul_left far pos.le).le

/-! ## The circuit -/

/-- The inner products of the rows of `A`, less their means under pure noise. -/
def gram (A : Fin n → κ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun a b => (∑ J, A a J * A b J) - if a = b then (Fintype.card κ : ℝ) else 0

/-- The column `i` is the first that grows, among the first `k` powers of `M`. -/
def GrowsFirst (B : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin k × Fin n) : Prop :=
  Grows B M i.1 i.2 ∧ ∀ i' : Fin k × Fin n, finProdFinEquiv i' < finProdFinEquiv i → ¬ Grows B M i'.1 i'.2

open Classical in
/-- The first column that grows. -/
def firstGrowing (k : ℕ) (B : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n) : ℝ :=
  ∑ i : Fin k × Fin n, if GrowsFirst B M i then column M (i.1 + 1) i.2 v else 0

theorem firstGrowing_eq {B : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (some : ∃ i : Fin k × Fin n, Grows B M i.1 i.2) :
    ∃ i : Fin k × Fin n, Grows B M i.1 i.2 ∧ firstGrowing k B M = column M (i.1 + 1) i.2 := by
  classical
  obtain ⟨i, hi, least⟩ := exists_min_image (univ.filter fun i : Fin k × Fin n => Grows B M i.1 i.2) finProdFinEquiv
    (some.imp fun i hi => mem_filter.2 ⟨mem_univ _, hi⟩)
  simp only [mem_filter, mem_univ, true_and] at hi least
  refine ⟨i, hi, funext fun v => ?_⟩
  rw [firstGrowing, sum_eq_single i (fun j _ ne => ite_eq_right fun h => ?_) (by simp),
    ite_eq_left ⟨hi, fun j lt h => (least j h).not_gt lt⟩]
  exact h.2 i ((least j h.1).lt_of_ne fun e => ne (finProdFinEquiv.injective e).symm) hi

/-- Arrange the tensor as an `n × n ^ P` matrix, and write down a column of a power of its Gram matrix. -/
def unfold {P W : ℕ} (k : ℕ) (B : ℝ) (T : Tensor (P + 1) n (Numeral W)) (v : Fin n) : Numeral W :=
  .of W (firstGrowing k B (gram fun a (J : Fin P → Fin n) => (T (Fin.cons a J)).value) v)

theorem easyReal_column (k : ℕ) : ∃ K : ℕ, ∀ (X : Type) [Bits X] (n Z : ℕ), 2 ≤ Z → n ≤ Z →
    ∀ M : X → Matrix (Fin n) (Fin n) ℝ, (∀ a b, EasyReal Z fun x => M x a b) →
      ∀ j ≤ k, ∀ u v, EasyReal (Z ^ K) fun x => column (M x) j u v := by
  induction k with
  | zero =>
    refine ⟨0, fun X _ n Z _ _ M _ j hj u v => ?_⟩
    obtain rfl := Nat.le_zero.1 hj
    exact (EasyReal.const ((Pi.single u 1 : Fin n → ℝ) v)).congr fun x => by rw [column_zero]
  | succ k ih =>
    obtain ⟨K, ih⟩ := ih
    have step : ∃ K' : ℕ, ∀ (X : Type) [Bits X] (n Z : ℕ), 2 ≤ Z → n ≤ Z →
        ∀ M : X → Matrix (Fin n) (Fin n) ℝ, (∀ a b, EasyReal Z fun x => M x a b) → ∀ y : X → Fin n → ℝ,
          (∀ a, EasyReal (Z ^ K) fun x => y x a) → ∀ v, EasyReal (Z ^ K') fun x => ∑ a, M x v a * y x a := by
      apply Exists.intro
      intro X _ n Z hZ hn M hM y hy v
      have : Z ^ K ≤ Z ^ K := le_rfl
      easy [hM, hy]
    obtain ⟨K', step⟩ := step
    refine ⟨K + K', fun X _ n Z hZ hn M hM j hj u v => ?_⟩
    obtain lt | rfl := hj.lt_or_eq
    · exact (ih X n Z hZ hn M hM j (by omega) u v).mono (Nat.pow_le_pow_right (by omega) (by omega))
    · exact ((step X n Z hZ hn M hM _ (ih X n Z hZ hn M hM k le_rfl u) v).congr fun x => by rw [column_succ]; rfl).mono
        (Nat.pow_le_pow_right (by omega) (by omega))

theorem localCirc_unfold (k : ℕ) : ∃ K : ℕ, ∀ P n W Z : ℕ, 2 ≤ Z → n ≤ Z → n ^ P ≤ Z → W ≤ Z → k ≤ Z → ∀ B,
    LocalCirc (unfold (n := n) (P := P) (W := W) k B) (Z ^ K) := by
  have entries : ∃ K : ℕ, ∀ P n W Z : ℕ, 2 ≤ Z → Fintype.card (Fin P → Fin n) ≤ Z → W ≤ Z → ∀ a b : Fin n,
      EasyReal (Z ^ K) fun T : Tensor (P + 1) n (Numeral W) =>
        gram (fun a (J : Fin P → Fin n) => (T (Fin.cons a J)).value) a b := by
    apply Exists.intro
    intro P n W Z hZ hn hW a b
    simp only [gram, of_apply]
    easy [EasyReal.value]
  have select : ∃ K : ℕ, ∀ (X : Type) [Bits X] (n W Z : ℕ), 2 ≤ Z → n ≤ Z → k ≤ Z → ∀ (B : ℝ)
      (M : X → Matrix (Fin n) (Fin n) ℝ), (∀ (j : Fin k) u v, EasyReal Z fun x => column (M x) j u v) →
        (∀ (j : Fin k) u v, EasyReal Z fun x => column (M x) (j + 1) u v) →
          LocalCirc (fun x v => Numeral.of W (firstGrowing k B (M x) v)) (Z ^ K) := by
    apply Exists.intro
    intro X _ n W Z hZ hn hk B M before after
    have ite {p : X → Prop} {f g : X → ℝ} {s t u : ℕ} := @EasyReal.ite X _ s t u f g p fun _ => Classical.propDecidable _
    unfold firstGrowing GrowsFirst Grows dotProduct
    easy [EasyReal.numeral, before, after, ite]
  obtain ⟨K₁, entries⟩ := entries
  obtain ⟨K₂, columns⟩ := easyReal_column k
  obtain ⟨K₃, select⟩ := select
  refine ⟨(K₁ + 1) * (K₂ + 1) * K₃, fun P n W Z hZ hn hP hW hk B => ?_⟩
  have h₁ : Z ≤ Z ^ (K₁ + 1) := Nat.le_self_pow (by omega) Z
  have h₂ : Z ^ (K₁ + 1) ≤ (Z ^ (K₁ + 1)) ^ (K₂ + 1) := Nat.le_self_pow (by omega) _
  have columns := fun j hj u v => (columns _ n (Z ^ (K₁ + 1)) (by omega) (by omega) _
    (fun a b => (entries P n W Z hZ (by simpa) hW a b).mono (Nat.pow_le_pow_right (by omega) K₁.le_succ)) j hj u v).mono
      (Nat.pow_le_pow_right (by omega) K₂.le_succ)
  rw [pow_mul, pow_mul]
  exact select _ n W _ (by omega) (by omega) (by omega) B _ (fun j => columns j j.2.le) fun j => columns _ j.2

/-! ## From the noise to the Gram matrix -/

theorem abs_dotProduct_sub_le {a a' c c' : κ → ℝ} {e h : ℝ} (ha : ∀ i, |a i - a' i| ≤ e) (hc : ∀ i, |c i - c' i| ≤ e)
    (ha' : ∀ i, |a' i| ≤ h) (hc' : ∀ i, |c i| ≤ h) : |a ⬝ᵥ c - a' ⬝ᵥ c'| ≤ Fintype.card κ * (2 * h * e) := by
  rw [dotProduct, dotProduct, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * h * e) fun i _ => ?_).trans_eq (by simp))
  rw [show a i * c i - a' i * c' i = (a i - a' i) * c i + a' i * (c i - c' i) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul (ha i) (hc' i) (abs_nonneg _) ((abs_nonneg _).trans (ha i)),
    mul_le_mul (ha' i) (hc i) (abs_nonneg _) ((abs_nonneg _).trans (ha' i))]

theorem dotProduct_gram (A : Fin n → κ → ℝ) (y : Fin n → ℝ) :
    y ⬝ᵥ gram A *ᵥ y = combine A y ⬝ᵥ combine A y - Fintype.card κ * y ⬝ᵥ y := by
  simp only [gram, combine, dotProduct, mulVec, of_apply, sub_mul, mul_sub, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, sum_mul_sum]
  congr 1
  · simp only [sum_mul, mul_sum]
    rw [sum_comm (s := univ (α := κ))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- If the quadratic form of `A` is under control on a fine net, then the Gram matrix of the rounded `A'` is close to
rank one. -/
theorem near_gram {A A' : Fin n → κ → ℝ} {x : Fin n → ℝ} (unit : x ⬝ᵥ x = 1) {H e L β : ℝ} (two : 2 ≤ H) (hn : n ≤ H)
    (hκ : Fintype.card κ ≤ H) (hL : 0 ≤ L) (hL' : L ≤ H) (he : 0 ≤ e) (fine : 12 * H ^ 6 * e ≤ 1) (hβ : 0 ≤ β)
    (hA : ∀ a J, |A a J| ≤ H) (hA' : ∀ a J, |A' a J| ≤ H) (rounded : ∀ a J, |A' a J - A a J| ≤ e)
    (net : ∀ y, y ⬝ᵥ y = 1 → ∃ y', (∀ a, |y a - y' a| ≤ e) ∧
      |combine A y' ⬝ᵥ combine A y' - Fintype.card κ * y' ⬝ᵥ y' - L * (x ⬝ᵥ y') ^ 2| ≤ β * y' ⬝ᵥ y') :
    Near (gram A') x L (2 * β + 1) := by
  refine near_of_quadratic (Matrix.ext fun a b => by simp only [gram, transpose_apply, of_apply, mul_comm, eq_comm])
    (by linarith) fun y hy => ?_
  obtain ⟨y', close, good⟩ := net y hy
  have power (i : ℕ) (hi : i ≤ 6) : H ^ i * e ≤ H ^ 6 * e :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hi) he
  have tiny : e ≤ 1 / 12 := by linarith [power 0 (by omega)]
  have y₁ (a) : |y a| ≤ 1 := (abs_le_length y a).trans_eq (length_unit hy)
  have y₂ (a) : |y' a| ≤ H := by linarith [abs_sub_abs_le_abs_sub (y' a) (y a), abs_sub_comm (y' a) (y a), close a, y₁ a]
  have y₃ (a) : |y a| ≤ H := by linarith [y₁ a]
  have x₁ (a) : |x a| ≤ H := by linarith [abs_le_length x a, length_unit unit]
  have cards {c h d : ℝ} (hc : c ≤ H) (hd : 0 ≤ h * d) : c * (2 * h * d) ≤ 2 * H * (h * d) := by nlinarith
  have size {u v : Fin n → ℝ} (hu : ∀ a, |u a| ≤ H) (hv : ∀ a, |v a| ≤ H) : |u ⬝ᵥ v| ≤ H ^ 3 :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum (g := fun _ => H * H) fun a _ => (abs_mul _ _).trans_le <|
      mul_le_mul (hu a) (hv a) (abs_nonneg _) (by linarith)).trans <| by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ', sq]
        exact mul_le_mul_of_nonneg_right hn (by positivity)
  have shift {u v u' v' : Fin n → ℝ} (hu : ∀ a, |u a - u' a| ≤ e) (hv : ∀ a, |v a - v' a| ≤ e) (hu' : ∀ a, |u' a| ≤ H)
      (hv' : ∀ a, |v a| ≤ H) : |u ⬝ᵥ v - u' ⬝ᵥ v'| ≤ 2 * (H ^ 2 * e) :=
    (abs_dotProduct_sub_le hu hv hu' hv').trans <| by
      rw [Fintype.card_fin]
      exact (cards hn (by positivity)).trans_eq (by ring)
  have entries (J) : |combine A' y J - combine A y' J| ≤ 2 * (H ^ 2 * e) := shift close (rounded · J) y₂ (hA' · J)
  have squares : |combine A' y ⬝ᵥ combine A' y - combine A y' ⬝ᵥ combine A y'| ≤ 4 * (H ^ 6 * e) :=
    (abs_dotProduct_sub_le entries entries (fun J => size y₂ (hA · J)) fun J => size y₃ (hA' · J)).trans <|
      (cards hκ (by positivity)).trans_eq (by ring)
  have lengths := shift close close y₂ y₃
  have along := shift (u := x) (u' := x) (fun _ => by simpa) close x₁ y₃
  have signal : |L * (x ⬝ᵥ y) ^ 2 - L * (x ⬝ᵥ y') ^ 2| ≤ 4 * (H ^ 6 * e) := by
    rw [← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_of_nonneg hL]
    refine (mul_le_mul hL' (mul_le_mul ((abs_add_le _ _).trans (add_le_add (size x₁ y₃) (size x₁ y₂))) along
      (abs_nonneg _) (by positivity)) (by positivity) (by linarith)).trans_eq (by ring)
  have mean : |Fintype.card κ * y ⬝ᵥ y - Fintype.card κ * y' ⬝ᵥ y'| ≤ 2 * (H ^ 3 * e) := by
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    exact (mul_le_mul hκ lengths (abs_nonneg _) (by linarith)).trans_eq (by ring)
  have short : β * y' ⬝ᵥ y' ≤ β * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 lengths).1, power 2 (by omega)]) hβ
  rw [dotProduct_gram]
  rw [abs_le] at squares signal mean good ⊢
  exact ⟨by linarith [power 3 (by omega)], by linarith [power 3 (by omega)]⟩

/-- The quadratic form of the signal plus the noise. -/
theorem abs_quadratic_le {G : Fin n → κ → ℝ} {x y : Fin n → ℝ} {X : κ → ℝ} (unit : x ⬝ᵥ x = 1) (unit' : X ⬝ᵥ X = 1)
    {strength c t : ℝ} (nonneg : 0 ≤ strength) (ht : 0 ≤ t)
    (long : |combine G y ⬝ᵥ combine G y - Fintype.card κ * y ⬝ᵥ y| ≤ c * y ⬝ᵥ y) (across : |X ⬝ᵥ combine G y| ≤ t * length y) :
    let A a J := strength * (x a * X J) + G a J
    |combine A y ⬝ᵥ combine A y - Fintype.card κ * y ⬝ᵥ y - strength ^ 2 * (x ⬝ᵥ y) ^ 2|
      ≤ (c + 2 * strength * t) * y ⬝ᵥ y := by
  intro A
  have split : combine A y = (strength * x ⬝ᵥ y) • X + combine G y := funext fun J => by
    simp only [A, combine, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have along := abs_dotProduct_le x y
  rw [length_unit unit, one_mul] at along
  have cross := mul_le_mul_of_nonneg_left (mul_le_mul along across (abs_nonneg _) (length_nonneg y)) nonneg
  rw [← abs_mul, ← abs_of_nonneg nonneg, ← abs_mul, abs_of_nonneg nonneg, abs_le] at cross
  simp only [split, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, unit',
    dotProduct_comm (combine G y) X]
  rw [← length_sq y] at *
  rw [abs_le] at long ⊢
  exact ⟨by linarith [cross.1, long.1], by linarith [cross.2, long.2]⟩

/-- The combination of the rows of the noise with the coefficients `y` has about the expected length, and is nearly
orthogonal to the signal. -/
def Typical {P : ℕ} (c t : ℝ) (x : Fin n → ℝ) (noise : Tensor (P + 1) n ℝ) (y : Fin n → ℝ) : Prop :=
  let g := combine (fun a (J : Fin P → Fin n) => noise (Fin.cons a J)) y
  |g ⬝ᵥ g - Fintype.card (Fin P → Fin n) * y ⬝ᵥ y| ≤ c * y ⬝ᵥ y ∧ |(fun J => ∏ l, x (J l)) ⬝ᵥ g| ≤ t * length y

theorem pr_not_typical {P : ℕ} {s t : ℝ} (nonneg : 0 ≤ s) (small : s ≤ 1 / 2) (ht : 0 ≤ t) {x : Fin n → ℝ}
    (unit : x ⬝ᵥ x = 1) (y : Fin n → ℝ) :
    (stdGaussian (Fin (P + 1) → Fin n)).real {noise | ¬ Typical (s * n ^ P) t x noise y}
      ≤ 2 * Real.exp (-(n ^ P * s ^ 2) / 8) + Real.exp (-t ^ 2 / 2) := by
  have tail := combine_tail nonneg small ht (X := fun J : Fin P → Fin n => ∏ l, x (J l))
    ((Pca.sum_prod_mul_prod (fun _ => x) fun _ => x).trans (by simp [unit])) y
  have arrange : Function.Injective fun p : Fin n × (Fin P → Fin n) => (Fin.cons p.1 p.2 : Fin (P + 1) → Fin n) :=
    fun p p' e => Prod.ext (Fin.cons_injective2 e).1 (Fin.cons_injective2 e).2
  have card : (Fintype.card (Fin P → Fin n) : ℝ) = n ^ P := by simp
  rw [← card]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) tail
  rw [← stdGaussian_map_comp arrange]
  refine le_trans (measure_mono fun noise h => ?_) (Measure.le_map_apply
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _).aemeasurable _)
  exact (not_and_or.1 h).imp not_le.1 not_le.1

/-- The circuit succeeds if the noise is typical on the net of all vectors that have `w` digits. -/
theorem overlaps_unfold {P w : ℕ} {strength c t : ℝ} {x : Fin n → ℝ} (unit : x ⬝ᵥ x = 1) {noise : Tensor (P + 1) n ℝ}
    (hn : 100 ≤ n) (fine : (2 * (n : ℝ) ^ (2 * P + 2)) ^ (k + 10) < 2 ^ w) (nonneg : 0 ≤ strength)
    (range : strength ≤ n ^ (P + 1)) (hc : 0 ≤ c) (ht : 0 ≤ t) {B : ℝ} (hB : B = 2 * (c + 2 * strength * t) + 1)
    (gap : 6 * B ≤ strength ^ 2) (steps : n * (40 * B) ^ k < (strength ^ 2 / 2) ^ k) (quiet : ∀ I, |noise I| ≤ n)
    (typical : ∀ b : Fin n → Numeral w, Typical c t x noise fun v => (b v).value) :
    Overlaps x (Pca.answer (unfold (W := w) k B) (spiked strength x noise)) := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have linear : (n : ℝ) ≤ n ^ (P + 1) := le_self_pow₀ (by linarith) (by omega)
  have square : (n : ℝ) ^ (2 * P + 2) = n ^ (P + 1) * n ^ (P + 1) := by ring
  generalize hH : (n : ℝ) ^ (2 * P + 2) = H at *
  have large : 100 * (n : ℝ) ^ (P + 1) ≤ H := square ▸ mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have one : 1 ≤ 2 * H := by linarith
  have pos : (0 : ℝ) < 2 ^ w := by positivity
  have within (i : ℕ) (hi : i ≤ k + 10) : (2 * H) ^ i < 2 ^ w := (pow_le_pow_right₀ one hi).trans_lt fine
  have tiny : 12 * H ^ 6 * (1 / 2 ^ w) ≤ 1 := by
    rw [mul_one_div, div_le_one pos]
    linarith [within 6 (by omega), show 0 ≤ H ^ 6 by positivity]
  have bounded (v) : |x v| ≤ 1 := (abs_le_length x v).trans_eq (length_unit unit)
  have unit' : (fun J : Fin P → Fin n => ∏ l, x (J l)) ⬝ᵥ (fun J => ∏ l, x (J l)) = 1 :=
    (Pca.sum_prod_mul_prod (fun _ => x) fun _ => x).trans (by simp [unit])
  have entry (I) : |spiked strength x noise I| ≤ H / 2 := by
    have : |strength * ∏ l, x (I l)| ≤ strength := by
      rw [abs_mul, abs_of_nonneg nonneg]
      exact mul_le_of_le_one_right nonneg (prod_induction _ (|·| ≤ 1)
        (fun a b ha hb => (abs_mul a b).trans_le (mul_le_one₀ ha (abs_nonneg b) hb)) abs_one.le fun _ _ => bounded _)
    linarith [quiet I, abs_add_le (strength * ∏ l, x (I l)) (noise I), show spiked strength x noise I = _ + _ from rfl,
      show |spiked strength x noise I| = |strength * ∏ l, x (I l) + noise I| from rfl]
  have written {u : ℝ} (hu : |u| < 2 ^ w) := (Numeral.abs_value_of_sub_lt hu).le
  have small : (1 : ℝ) / 2 ^ w ≤ 1 := div_le_one_of_le₀ (by linarith [within 0 (by omega)]) pos.le
  have read (I) := written ((entry I).trans_lt (by linarith [within 1 (by omega)]))
  have hβ : 0 ≤ c + 2 * strength * t := by positivity
  have near : Near (gram fun a (J : Fin P → Fin n) => (Numeral.of w (spiked strength x noise (Fin.cons a J))).value) x
      (strength ^ 2) B := by
    refine hB ▸ near_gram (A := fun a J => spiked strength x noise (Fin.cons a J)) unit (H := H) (by linarith)
      (by linarith) ?_ (sq_nonneg _) ?_ (by positivity) tiny hβ (fun a J => by linarith [entry (Fin.cons a J)])
      (fun a J => ?_) (fun a J => read _) fun y hy => ⟨fun v => (Numeral.of w (y v)).value, fun v => ?_, ?_⟩
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact hH ▸ pow_le_pow_right₀ (by linarith) (by omega)
    · exact (pow_le_pow_left₀ nonneg range 2).trans_eq ((sq _).trans square.symm)
    · linarith [entry (Fin.cons a J), read (Fin.cons a J), abs_sub_abs_le_abs_sub
        (Numeral.of w (spiked strength x noise (Fin.cons a J))).value (spiked strength x noise (Fin.cons a J))]
    · exact (abs_sub_comm _ _).trans_le (written ((abs_le_length y v).trans_lt
        ((length_unit hy).trans_lt (by simpa using within 0 (by omega)))))
    · simpa only [spiked, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using
        abs_quadratic_le unit unit' nonneg ht (typical fun v => .of w (y v)).1 (typical fun v => .of w (y v)).2
  have hB' : 1 ≤ B := by linarith
  obtain ⟨i, grows, output⟩ := firstGrowing_eq (near.exists_grows unit (by linarith) gap steps)
  refine near.overlaps unit (by linarith) grows (e := 1 / 2 ^ w) (fun v => ?_) ?_
  · rw [Pca.answer, unfold, output]
    refine written ((abs_le_length _ v).trans_lt ((near.length_column_le unit (sq_nonneg _) (by linarith) _ _).trans_lt
      ((pow_le_pow_left₀ (by positivity) ?_ _).trans_lt (within _ (by omega)))))
    linarith [(pow_le_pow_left₀ nonneg range 2).trans_eq ((sq _).trans square.symm)]
  · rw [mul_one_div, div_le_iff₀ pos]
    linarith [within 1 (by omega)]

/-- The parameters. The strength is at least `r q`, where `r = (n m) ^ (1/4)` is the threshold for an `n × m` matrix and
`q` is the margin. -/
theorem budget {N m r q strength B : ℝ} (hN : 100 ≤ N) (wide : N ^ 2 ≤ m) (hr : 0 < r) (fourth : r ^ 4 = N * m)
    (six : 6 ≤ q) (root : q ^ 2 ≤ N) (margin : N ^ 2 ≤ q ^ k) (many : 80 ^ k < N) (strong : r * q ≤ strength)
    (hB : B = 2 * (r ^ 2 * q / (6 * m) * m + 2 * strength * (r / 12)) + 1) :
    r ^ 2 * q / (6 * m) ≤ 1 / 2 ∧ 6 * B ≤ strength ^ 2 ∧ N * (40 * B) ^ k < (strength ^ 2 / 2) ^ k ∧
      2 * Real.exp (-(m * (r ^ 2 * q / (6 * m)) ^ 2) / 8) + Real.exp (-(r / 12) ^ 2 / 2)
        ≤ 3 * Real.exp (-(N * q / 288)) := by
  have pos : 0 < N := by linarith
  have hq : 0 < q := by linarith
  have hm : 0 < m := lt_of_lt_of_le (by positivity) wide
  have tall : N * q ≤ r ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).1 <|
    calc (N * q) ^ 2 = N ^ 2 * q ^ 2 := by ring
      _ ≤ m * N := by gcongr
      _ = _ := by linarith
  have narrow : r ^ 2 * q ≤ m := (sq_le_sq₀ (by positivity) (by positivity)).1 <|
    calc (r ^ 2 * q) ^ 2 = N * m * q ^ 2 := by rw [← fourth]; ring
      _ ≤ N * m * N := by gcongr
      _ = N ^ 2 * m := by ring
      _ ≤ m * m := by gcongr
      _ = _ := (sq _).symm
  have nonneg : 0 ≤ strength := le_trans (by positivity) strong
  have noise_le : B * q ≤ strength ^ 2 := by
    rw [hB, show r ^ 2 * q / (6 * m) * m = r ^ 2 * q / 6 by field_simp]
    have h₁ := pow_le_pow_left₀ (by positivity) strong 2
    have h₂ := mul_le_mul_of_nonneg_left strong nonneg
    have h₃ : 600 * (6 * q) ≤ r ^ 2 * (q * q) := by gcongr; nlinarith
    linarith
  have hB' : 0 < B := hB ▸ by positivity
  have gap : 6 * B ≤ strength ^ 2 := by nlinarith
  refine ⟨(div_le_iff₀ (by positivity)).2 (by linarith), gap, ?_, ?_⟩
  · have L : 0 < (strength ^ 2 / 2) ^ k := pow_pos (by linarith) k
    refine lt_of_mul_lt_mul_right ?_ (pow_nonneg hq.le k)
    calc N * (40 * B) ^ k * q ^ k = N * (40 * (B * q)) ^ k := by rw [mul_assoc, ← mul_pow, mul_assoc]
      _ ≤ N * (80 * (strength ^ 2 / 2)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) pos.le
      _ < N * (N * (strength ^ 2 / 2) ^ k) := by rw [mul_pow]; gcongr
      _ = (strength ^ 2 / 2) ^ k * N ^ 2 := by ring
      _ ≤ _ := by gcongr
  · have h₁ : m * (r ^ 2 * q / (6 * m)) ^ 2 = N * q ^ 2 / 36 := by
      rw [div_pow, mul_pow, ← pow_mul, fourth]
      field_simp
      norm_num
    have h₂ : Real.exp (-(N * q ^ 2 / 36) / 8) ≤ Real.exp (-(N * q / 288)) :=
      Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left six (mul_pos pos hq).le, mul_pos pos hq])
    have h₃ : Real.exp (-(r / 12) ^ 2 / 2) ≤ Real.exp (-(N * q / 288)) := Real.exp_le_exp.2 (by linarith)
    rw [h₁]
    linarith

/-- About `D lg n` digits are enough, so the net has `exp (O(n ln n))` points. -/
theorem exists_digits (hn : 2 ≤ n) (a b : ℕ) : ∃ w : ℕ, (2 * (n : ℝ) ^ a) ^ b < 2 ^ w ∧ w < n ^ ((a + 1) * (b + 1)) ∧
    (Fintype.card (Fin n → Numeral w) : ℝ) ≤ Real.exp ((2 * ((a + 1) * (b + 1) : ℕ) + 1) * (n * Real.log n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have one : (1 : ℝ) ≤ n ^ a := one_le_pow₀ (by linarith)
  obtain ⟨w, low, high⟩ := exists_nat_pow_near (x := (2 * (n : ℝ) ^ a) ^ b) (one_le_pow₀ (by linarith)) one_lt_two
  have coarse : 2 ^ (w + 1) ≤ n ^ ((a + 1) * (b + 1)) := Nat.cast_le (α := ℝ).1 <| by
    push_cast
    calc (2 : ℝ) ^ (w + 1) ≤ (2 * n ^ a) ^ b * (2 * n ^ a) := by rw [pow_succ]; gcongr; linarith
      _ ≤ (n * n ^ a) ^ (b + 1) := by rw [← pow_succ]; gcongr
      _ = _ := by ring
  refine ⟨w + 1, high, Nat.lt_two_pow_self.trans_le coarse, ?_⟩
  generalize (a + 1) * (b + 1) = D at *
  rw [show (2 * D + 1) * (n * Real.log n) = ((2 * D + 1) * n : ℕ) * Real.log n by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log (by linarith), pow_mul, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_le]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  refine Nat.pow_le_pow_left ?_ n
  rw [pow_succ' n, pow_mul', pow_mul']
  gcongr

end Unfolding

open Unfolding Pca Filter in
/-- **Tensor unfolding** solves tensor PCA of order `P ≥ 3` in polynomial size, at every strength from
`n ^ (P / 4 + δ)` to `n ^ P`. -/
theorem unfolding_finds_signals (P : ℕ) (hP : 3 ≤ P) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ strength : ℝ,
    (n : ℝ) ^ (P / 4 + δ : ℝ) ≤ strength → strength ≤ n ^ P → PcaSolvable P n strength (n ^ C) 0.95 := by
  classical
  obtain ⟨P, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
  obtain ⟨γ, hγ, le_δ, le_half⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ γ ≤ 1 / 2 :=
    ⟨_, lt_min hδ one_half_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / γ)
  obtain ⟨K, circuit⟩ := localCirc_unfold k
  obtain ⟨D, hD⟩ : ∃ D, (2 * P + 2 + 1) * (k + 10 + 1) = D := ⟨_, rfl⟩
  have hPD : P + 1 ≤ D := hD ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨D * (K + 3), ?_⟩
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop k, eventually_gt_atTop (80 ^ k),
    show ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (P + 1) * Real.exp (-(n : ℝ) ^ 2 / 2) ≤ 0.025 by growth,
    show ∀ᶠ n : ℕ in atTop, 3 * Real.exp (-(n * Real.log n)) ≤ 0.025 by growth,
    show ∀ᶠ n : ℕ in atTop, 288 * ((2 * D + 2) * Real.log n) ≤ (n : ℝ) ^ γ ∧ 6 ≤ (n : ℝ) ^ γ by growth]
    with n hn hkn many tail tail' ⟨logs, six⟩ strength strong range
  have : NeZero n := ⟨by omega⟩
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0 : ℝ) < n := by linarith
  obtain ⟨r, hr, fourth, strong⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 4 = n * n ^ P ∧ r * n ^ γ ≤ strength := by
    refine ⟨n ^ ((P + 1 : ℕ) / 4 : ℝ), by positivity, ?_, le_trans ?_ strong⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le, ← pow_succ', ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    · rw [← Real.rpow_add pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have root : ((n : ℝ) ^ γ) ^ 2 ≤ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)).trans_eq (Real.rpow_one _)
  have margin : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ γ) ^ k := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul pos.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith [(div_le_iff₀ hγ).1 hk])
  generalize (n : ℝ) ^ γ = q at *
  have nonneg : 0 ≤ strength := le_trans (by positivity) strong
  obtain ⟨small, gap, steps, rare⟩ := budget hn' (pow_le_pow_right₀ (by linarith) (by omega)) hr fourth six root margin
    (by exact_mod_cast many) strong rfl
  generalize hB : 2 * (r ^ 2 * q / (6 * n ^ P) * n ^ P + 2 * strength * (r / 12)) + 1 = B at gap steps
  obtain ⟨w, fine, hw, few⟩ := exists_digits (n := n) (by omega) (2 * P + 2) (k + 10)
  rw [hD] at hw few
  have hZ : n ≤ n ^ D := Nat.le_self_pow (by omega) n
  have hA := measurable_answer (unfold (n := n) (P := P) (W := w) k B)
  refine pcaSolvable_of_fewer_digits (hw.le.trans (pow_mul n D _ ▸ Nat.le_self_pow (by omega) _))
    ((circuit P n w (n ^ D) (by omega) hZ (Nat.pow_le_pow_right (by omega) (by omega)) hw.le (by omega) B).hasCirc.mono ?_)
    (le_of_le_of_eq ?_ (pr_overlaps_eq hA _).symm)
  · simp only [len_fun, len_prod, len_bool, Fintype.card_fin]
    have : 1 + 2 * w * 1 ≤ n ^ D * n ^ D := le_trans (by omega) (Nat.mul_le_mul_right (n ^ D) (show 2 ≤ n ^ D by omega))
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hZ this)).trans_eq (by ring)
  refine le_of_eq_of_le (by simp) (integral_mono_ae (integrable_const 0.95) (isTest_success hA _).integrable
    (uniformSphere_ae_unit.mono fun x unit => ?_))
  replace unit : x ⬝ᵥ x = 1 := by simpa only [sq, dotProduct] using unit
  have event : MeasurableSet {noise | Overlaps x (answer (unfold (W := w) k B) (spiked strength x noise))} :=
    ((measurable_finds hA strength).fun_comp (measurable_const.prodMk measurable_id)).setOf
  have loud := stdGaussian_exists_abs_ge_le (ι := Fin (P + 1) → Fin n) n.cast_nonneg
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at loud
  have odd : (stdGaussian (Fin (P + 1) → Fin n)).real {noise | ∃ b : Fin n → Numeral w,
      ¬ Typical (r ^ 2 * q / (6 * n ^ P) * n ^ P) (r / 12) x noise fun v => (b v).value} ≤ 0.025 := by
    refine (measureReal_exists_le _).trans <| (sum_le_sum fun b _ =>
      (pr_not_typical (by positivity) small (by positivity) unit _).trans rare).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right few (by positivity)).trans (le_trans ?_ tail')
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    linarith [mul_le_mul_of_nonneg_left logs pos.le]
  dsimp only
  rw [success, integral_ite_one event, ← sub_le_sub_iff_left 1, ← probReal_compl_eq_one_sub event]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans ((add_le_add (loud.trans tail) odd).trans
    (by norm_num)))
  intro noise fails
  by_contra quiet
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le, not_not] at quiet
  exact fails (overlaps_unfold unit hn fine nonneg range (by positivity) (by positivity) hB.symm gap steps
    (fun I => (quiet.1 I).le) quiet.2)

end CliqueToHypergraph
