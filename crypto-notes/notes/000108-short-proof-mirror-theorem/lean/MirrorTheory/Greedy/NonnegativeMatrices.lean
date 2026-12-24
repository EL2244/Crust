import Shared.LinearAlgebra.Frobenius
import Shared.LinearAlgebra.OperatorNormBounds
/-!
# Matrices with non-negative entries

Two ways to bound such a matrix: by the sums of its rows and columns, and entry by entry. Both respect sums and products.
-/
noncomputable section
open Finset Matrix

namespace MirrorTheory
variable {Ω ι : Type} {A A' B B' : Matrix Ω Ω ℝ} {a b : ℝ}

/-- The entries of `A` are non-negative, and at most those of `B`. -/
def Below (A B : Matrix Ω Ω ℝ) : Prop := ∀ x y, 0 ≤ A x y ∧ A x y ≤ B x y

theorem Below.trans (h : Below A A') (h' : Below A' B) : Below A B := fun x y => ⟨(h x y).1, (h x y).2.trans (h' x y).2⟩

theorem Below.add (h : Below A B) (h' : Below A' B') : Below (A + A') (B + B') := fun x y =>
  ⟨add_nonneg (h x y).1 (h' x y).1, add_le_add (h x y).2 (h' x y).2⟩

theorem Below.smul (h : Below A B) (ha : 0 ≤ a) : Below (a • A) (a • B) := fun x y =>
  ⟨mul_nonneg ha (h x y).1, mul_le_mul_of_nonneg_left (h x y).2 ha⟩

theorem Below.sum {s : Finset ι} {A B : ι → Matrix Ω Ω ℝ} (h : ∀ i ∈ s, Below (A i) (B i)) :
    Below (∑ i ∈ s, A i) (∑ i ∈ s, B i) := fun x y => by
  simp only [Matrix.sum_apply]
  exact ⟨sum_nonneg fun i hi => (h i hi x y).1, sum_le_sum fun i hi => (h i hi x y).2⟩

variable [Fintype Ω]

theorem Below.mul (h : Below A B) (h' : Below A' B') : Below (A * A') (B * B') := fun x y => by
  simp only [Matrix.mul_apply]
  exact ⟨sum_nonneg fun z _ => mul_nonneg (h x z).1 (h' z y).1,
    sum_le_sum fun z _ => mul_le_mul (h x z).2 (h' z y).2 (h' z y).1 ((h x z).1.trans (h x z).2)⟩

theorem Below.trace_le (h : Below A B) : A.trace ≤ B.trace := sum_le_sum fun x _ => (h x x).2

/-- The entries are non-negative, and every row and every column sums to at most `a`. -/
structure LineSums (A : Matrix Ω Ω ℝ) (a : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y ≤ a
  col : ∀ y, ∑ x, A x y ≤ a

namespace LineSums

theorem of_symm (symm : ∀ x y, A x y = A y x) (nonneg : ∀ x y, 0 ≤ A x y) (row : ∀ x, ∑ y, A x y ≤ a) : LineSums A a :=
  ⟨nonneg, row, fun y => (sum_congr rfl fun x _ => symm x y).trans_le (row y)⟩

theorem below (h : LineSums A a) : Below A A := fun x y => ⟨h.nonneg x y, le_rfl⟩

theorem mono (h : LineSums A a) (le : a ≤ b) : LineSums A b :=
  ⟨h.nonneg, fun x => (h.row x).trans le, fun y => (h.col y).trans le⟩

theorem transpose (h : LineSums A a) : LineSums Aᵀ a := ⟨fun x y => h.nonneg y x, h.col, h.row⟩

theorem one [DecidableEq Ω] : LineSums (1 : Matrix Ω Ω ℝ) 1 :=
  ⟨fun x y => by rw [Matrix.one_apply]; positivity, by simp [Matrix.one_apply], by simp [Matrix.one_apply]⟩

theorem add (h : LineSums A a) (h' : LineSums B b) : LineSums (A + B) (a + b) :=
  ⟨fun x y => add_nonneg (h.nonneg x y) (h'.nonneg x y), fun x => sum_add_distrib.trans_le (add_le_add (h.row x) (h'.row x)),
    fun y => sum_add_distrib.trans_le (add_le_add (h.col y) (h'.col y))⟩

theorem smul (h : LineSums A a) (hb : 0 ≤ b) : LineSums (b • A) (b * a) :=
  ⟨fun x y => mul_nonneg hb (h.nonneg x y), fun x => (mul_sum _ _ b).ge.trans (mul_le_mul_of_nonneg_left (h.row x) hb),
    fun y => (mul_sum _ _ b).ge.trans (mul_le_mul_of_nonneg_left (h.col y) hb)⟩

theorem sum {s : Finset ι} {A : ι → Matrix Ω Ω ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, LineSums (A i) (a i)) :
    LineSums (∑ i ∈ s, A i) (∑ i ∈ s, a i) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩ <;> simp only [Matrix.sum_apply]
  · exact sum_nonneg fun i hi => (h i hi).nonneg x y
  · exact sum_comm.trans_le (sum_le_sum fun i hi => (h i hi).row x)
  · exact sum_comm.trans_le (sum_le_sum fun i hi => (h i hi).col y)

theorem mulVec_nonneg (h : LineSums A a) {v : Ω → ℝ} (hv : ∀ x, 0 ≤ v x) (x : Ω) : 0 ≤ (A *ᵥ v) x :=
  sum_nonneg fun y _ => mul_nonneg (h.nonneg x y) (hv y)

theorem vecMul_nonneg (h : LineSums A a) {v : Ω → ℝ} (hv : ∀ x, 0 ≤ v x) (y : Ω) : 0 ≤ (v ᵥ* A) y :=
  sum_nonneg fun x _ => mul_nonneg (hv x) (h.nonneg x y)

theorem vecMul_le (h : LineSums A a) {v : Ω → ℝ} (hb : 0 ≤ b) (hv : ∀ x, v x ≤ b) (y : Ω) : (v ᵥ* A) y ≤ b * a :=
  (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hv x) (h.nonneg x y)).trans ((h.smul hb).col y)

theorem mul (h : LineSums A a) (h' : LineSums B b) : LineSums (A * B) (a * b) := by
  have col {A B : Matrix Ω Ω ℝ} {a b : ℝ} (h : LineSums A a) (h' : LineSums B b) (y : Ω) : ∑ x, (A * B) x y ≤ a * b := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul]
    exact h'.vecMul_le ((sum_nonneg fun x _ => h.nonneg x y).trans (h.col y)) h.col y
  refine ⟨fun x y => (h.below.mul h'.below x y).1, fun x => ?_, col h h'⟩
  have := col h'.transpose h.transpose x
  rwa [← transpose_mul, mul_comm b] at this

/-- Schur's test. -/
theorem opNorm_le (h : LineSums A a) (ha : 0 ≤ a) : A.opNorm ≤ a :=
  opNorm_le_of_row_col_sums ha (by simpa only [Real.norm_of_nonneg (h.nonneg _ _)] using h.row)
    (by simpa only [Real.norm_of_nonneg (h.nonneg _ _)] using h.col)

theorem frobeniusNorm_mul_le (h : LineSums A a) (ha : 0 ≤ a) (hB : B.frobeniusNorm ≤ b) : (A * B).frobeniusNorm ≤ a * b :=
  (frobeniusNorm_mul_le_opNorm_mul A B).trans (mul_le_mul (h.opNorm_le ha) hB (frobeniusNorm_nonneg _) ha)

theorem l2Norm_mulVec_le (h : LineSums A a) (ha : 0 ≤ a) (v : Ω → ℝ) : l2Norm (A *ᵥ v) ≤ a * l2Norm v :=
  (Matrix.l2Norm_mulVec_le A v).trans (mul_le_mul_of_nonneg_right (h.opNorm_le ha) (l2Norm_nonneg v))

theorem quadratic_le (h : LineSums A a) (ha : 0 ≤ a) (v : Ω → ℝ) : v ⬝ᵥ A *ᵥ v ≤ a * l2Norm v ^ 2 := by
  linarith [dotProduct_le_l2Norm_mul v (A *ᵥ v), mul_le_mul_of_nonneg_left (h.l2Norm_mulVec_le ha v) (l2Norm_nonneg v)]

end LineSums

/-- The Cauchy–Schwarz inequality for a trace. -/
theorem trace_mul_le (hA : A.frobeniusNorm ≤ a) (hB : B.frobeniusNorm ≤ b) : (A * B).trace ≤ a * b :=
  (le_abs_self _).trans ((norm_trace_mul_le_frobeniusNorm A B).trans
    (mul_le_mul hA hB (frobeniusNorm_nonneg B) ((frobeniusNorm_nonneg A).trans hA)))

end MirrorTheory
