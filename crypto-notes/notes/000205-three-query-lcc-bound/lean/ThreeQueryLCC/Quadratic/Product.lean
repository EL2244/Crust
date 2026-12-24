import ThreeQueryLCC.Quadratic.Noise
import ThreeQueryLCC.Quadratic.Tensor
import Shared.LinearAlgebra.OperatorNorm

/-!
# Products of quadratic families

To apply `M x * M' x`, take both states and let each operator use its own. The noise of the second operator is added to
the noise of the first, which the second operator has meanwhile stretched. A matrix that does not depend on `x` needs no
state and makes no noise, so Lemma 7.3(b) is a special case.
-/

noncomputable section

namespace ThreeQueryLCC

open Matrix Finset
open Fintype (card)
open scoped Kronecker

variable {X l m n U U' : Type} [Fintype U] [Fintype U']

namespace Realization

/-- A matrix that does not depend on `x` needs no state. -/
def const (X : Type) (A : Matrix m n ℝ) : Realization (fun _ : X => A) Unit where
  state _ _ := 1
  block i j := of fun _ _ => A i j
  unit _ := by simp [dotProduct]
  symm _ _ := rfl
  entry _ _ _ := by simp [dotProduct, mulVec]

variable [Fintype m] {M : X → Matrix l m ℝ} {M' : X → Matrix m n ℝ}

/-- The product of two operators, each acting on its own state. -/
def mul (G : Realization M U) (G' : Realization M' U') : Realization (fun x => M x * M' x) (U × U') where
  state x := tensor (G.state x) (G'.state x)
  block i j := ∑ h, G.block i h ⊗ₖ G'.block h j
  unit x := by rw [tensor_dotProduct, G.unit, G'.unit, mul_one]
  symm i j := (transpose_sum _ _).trans (sum_congr rfl fun _ _ => isSymm_kronecker (G.symm _ _) (G'.symm _ _))
  entry x i j := by
    simp only [sum_mulVec, dotProduct_sum, kronecker_mulVec_tensor, tensor_dotProduct, G.entry, G'.entry,
      Matrix.mul_apply]

theorem slice_mul (G : Realization M U) (G' : Realization M' U') (x : X) (k : U × U') :
    (G.mul G').slice x k = G.slice x k.1 * G'.slice x k.2 := by
  ext i j
  simp only [slice, mul, of_apply, sum_mulVec, kronecker_mulVec_tensor, Finset.sum_apply]
  rfl

variable [Fintype l] [Fintype n]

theorem noise_const (A : Matrix m n ℝ) (x : X) (v : n → ℝ) : (const X A).noise x v = 0 := by
  have (k : Unit) : (const X A).defect x k = 0 := by
    ext i j
    simp [defect, slice, const, mulVec, dotProduct]
  simp [noise_eq, this]

/-- The noise of a product, if the operator on the left multiplies squared lengths by at most `B`. -/
theorem noise_mul_le (G : Realization M U) (G' : Realization M' U') (x : X) {B : ℝ}
    (hB : ∀ w, l2Norm (M x *ᵥ w) ^ 2 + G.noise x w ≤ B * l2Norm w ^ 2) (v : n → ℝ) :
    (G.mul G').noise x v ≤ G.noise x (M' x *ᵥ v) + B * G'.noise x v := by
  have total := (G.mul G').sum_sq_slice x v
  simp only [Fintype.sum_prod_type, slice_mul, ← mulVec_mulVec, G'.sum_sq_mulVec_slice, sum_add_distrib,
    G.sum_sq_slice] at total
  have stretched : ∑ k, ∑ k', l2Norm (G.slice x k *ᵥ G'.defect x k' *ᵥ v) ^ 2 ≤ B * G'.noise x v := by
    rw [sum_comm, G'.noise_eq, Finset.mul_sum]
    exact sum_le_sum fun k' _ => (G.sum_sq_slice x _).trans_le (hB _)
  linarith

end Realization

open Realization

variable [Fintype l] [Fintype m] [Fintype n] {M : X → Matrix l m ℝ} {M' : X → Matrix m n ℝ} {L L' ω ω' : ℝ}

theorem isQuadratic_iff : IsQuadratic M L ω ↔ ∃ (U : Type) (_ : Fintype U) (G : Realization M U),
    Real.log (card U) ≤ L ∧ ∀ x v, G.noise x v ≤ ω * l2Norm v ^ 2 := by
  simp only [IsQuadratic, dotProduct_self_eq_l2Norm_sq]

theorem isQuadratic_const (A : Matrix m n ℝ) : IsQuadratic (fun _ : X => A) 0 0 :=
  ⟨Unit, _, const X A, by simp, fun x v => by rw [noise_const, zero_mul]⟩

/-- **Lemma 7.4** for two factors. -/
theorem IsQuadratic.mul (h : IsQuadratic M L ω) (h' : IsQuadratic M' L' ω') (hω : 0 ≤ ω) {noise : ℝ}
    (bound : ∀ x, ω * (M' x).opNorm ^ 2 + ((M x).opNorm ^ 2 + ω) * ω' ≤ noise) :
    IsQuadratic (fun x => M x * M' x) (L + L') noise := by
  rw [isQuadratic_iff] at h h' ⊢
  obtain ⟨U, _, G, size, small⟩ := h
  obtain ⟨U', _, G', size', small'⟩ := h'
  refine ⟨_, _, G.mul G', log_card_prod_le size size', fun x v => ?_⟩
  calc (G.mul G').noise x v ≤ G.noise x (M' x *ᵥ v) + ((M x).opNorm ^ 2 + ω) * G'.noise x v :=
        G.noise_mul_le G' x (fun w => by linarith [l2Norm_mulVec_sq_le (M x) w, small x w]) v
    _ ≤ ω * ((M' x).opNorm ^ 2 * l2Norm v ^ 2) + ((M x).opNorm ^ 2 + ω) * (ω' * l2Norm v ^ 2) :=
        add_le_add ((small x _).trans (mul_le_mul_of_nonneg_left (l2Norm_mulVec_sq_le _ v) hω))
          (mul_le_mul_of_nonneg_left (small' x v) (by positivity))
    _ ≤ noise * l2Norm v ^ 2 := by linarith [mul_le_mul_of_nonneg_right (bound x) (sq_nonneg (l2Norm v))]

/-- **Lemma 7.3(b)**, on the left. -/
theorem IsQuadratic.const_mul (h : IsQuadratic M' L 1) {A : Matrix l m ℝ} (hA : A.opNorm ≤ 1) :
    IsQuadratic (fun x => A * M' x) L 1 := by
  simpa using (isQuadratic_const A).mul h le_rfl (noise := 1) fun _ => by nlinarith [A.opNorm_nonneg]

/-- **Lemma 7.3(b)**, on the right. -/
theorem IsQuadratic.mul_const (h : IsQuadratic M L 1) {A : Matrix m n ℝ} (hA : A.opNorm ≤ 1) :
    IsQuadratic (fun x => M x * A) L 1 := by
  simpa using h.mul (isQuadratic_const A) zero_le_one (noise := 1) fun _ => by nlinarith [A.opNorm_nonneg]

theorem IsQuadratic.smul (h : IsQuadratic M L ω) (c : ℝ) : IsQuadratic (fun x => c • M x) L (c ^ 2 * ω) := by
  obtain ⟨U, _, G, size, small⟩ := h
  let G' : Realization (fun x => c • M x) U :=
    ⟨G.state, fun i j => c • G.block i j, G.unit, fun i j => (G.symm i j).smul c, fun x i j => by
      rw [smul_mulVec, dotProduct_smul, G.entry, Matrix.smul_apply]⟩
  have slices (x k) : G'.slice x k = c • G.slice x k := by
    ext i j
    exact congrFun (smul_mulVec c _ _) k
  refine ⟨U, _, G', size, fun x v => ?_⟩
  have total := G'.sum_sq_slice x v
  simp only [slices, smul_mulVec, l2Norm_real_smul, mul_pow, sq_abs, ← Finset.mul_sum, G.sum_sq_slice] at total
  linarith [mul_le_mul_of_nonneg_left (small x v) (sq_nonneg c)]

end ThreeQueryLCC
