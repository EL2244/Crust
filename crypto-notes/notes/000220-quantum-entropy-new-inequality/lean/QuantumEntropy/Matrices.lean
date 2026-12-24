import Shared.Quantum.Entropy.Marginals
import Shared.LinearAlgebra.Loewner
import Shared.LinearAlgebra.TraceNorm
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# Norms of matrices with compound indices

Standard facts about contracting tensors along some of their indices, and the bounds (4.4) on the entropy by the largest
Schmidt coefficient and by the sum of them all.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false

/-! ## Bounds on a logarithmic scale -/

theorem two_rpow_pos (k : ℝ) : (0 : ℝ) < 2 ^ k := Real.rpow_pos_of_pos two_pos k

theorem two_rpow_le {k l : ℝ} (h : k ≤ l) : (2 : ℝ) ^ k ≤ 2 ^ l := Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem two_rpow_mul (k l : ℝ) : (2 : ℝ) ^ k * 2 ^ l = 2 ^ (k + l) := (Real.rpow_add two_pos k l).symm

theorem sq_le_two_rpow_of_le_mul {x a b k l m : ℝ} (h₀ : 0 ≤ x) (h : x ≤ a * b) (ha : a ^ 2 ≤ 2 ^ k) (hb : b ^ 2 ≤ 2 ^ l)
    (hm : k + l ≤ m) : x ^ 2 ≤ 2 ^ m :=
  calc x ^ 2 ≤ (a * b) ^ 2 := pow_le_pow_left₀ h₀ h 2
    _ ≤ 2 ^ k * 2 ^ l := (mul_pow a b 2).trans_le (mul_le_mul ha hb (sq_nonneg b) (two_rpow_pos k).le)
    _ ≤ 2 ^ m := (two_rpow_mul k l).trans_le (two_rpow_le hm)

variable {I X Y Z X' Y' : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y']

/-! ## Regrouping indices -/

/-- Proves that a function which rearranges the components of a tuple is injective. -/
macro "rearranges" : tactic => `(tactic| (intro x y h; simp only [Prod.ext_iff] at h ⊢; simp only [h, and_self]))

/-- A map between two pairs of registers, with the indices of the first registers as rows and those of the second as columns. -/
def regroup (M : Matrix (X × Y) (X' × Y') ℂ) : Matrix (X × X') (Y × Y') ℂ := of fun x y => M (x.1, y.1) (x.2, y.2)

theorem frobeniusNorm_regroup (M : Matrix (X × Y) (X' × Y') ℂ) : (regroup M).frobeniusNorm = M.frobeniusNorm := by
  simp only [regroup, frobeniusNorm_def, Fintype.sum_prod_type, of_apply]
  exact congrArg _ (sum_congr rfl fun _ _ => sum_comm)

/-! ## Contracting indices -/

/-- Apply `A`, and then apply `B` to a part of the output. -/
theorem opNorm_chain_le (A : Matrix (I × X) Y ℂ) (B : Matrix Z X ℂ) :
    (of fun (p : I × Z) y => ∑ x, B p.2 x * A (p.1, x) y).opNorm ≤ B.opNorm * A.opNorm := by
  classical
  refine le_of_eq_of_le (congrArg opNorm ?_) (opNorm_mul_le_of_le (opNorm_one_kronecker_le (l := I) B) (le_refl A.opNorm))
  ext p y
  exact (one_kronecker_mul_apply B A p y).symm

/-- The same, where `B` has a further input of its own. -/
theorem opNorm_chain_le' (A : Matrix (I × X) Y ℂ) (B : Matrix Z (X × Y') ℂ) :
    (of fun (p : I × Z) (q : Y × Y') => ∑ x, B p.2 (x, q.2) * A (p.1, x) q.1).opNorm ≤ B.opNorm * A.opNorm := by
  classical
  let A' := (A ⊗ₖ (1 : Op Y')).submatrix (fun p : I × X × Y' => ((p.1, p.2.1), p.2.2)) id
  have hA : A'.opNorm ≤ A.opNorm :=
    (opNorm_submatrix_le _ (by rearranges) Function.injective_id).trans (opNorm_kronecker_one_le A)
  refine le_of_eq_of_le (congrArg opNorm ?_) ((opNorm_chain_le A' B).trans (mul_le_mul_of_nonneg_left hA (opNorm_nonneg B)))
  ext p q
  simp [A', Fintype.sum_prod_type, Matrix.one_apply]

/-- A partial trace does not increase the trace norm. -/
theorem traceNorm_partialTrace_le [DecidableEq I] [DecidableEq Y] (M : Matrix (I × X) (I × Y) ℂ) :
    (of fun x y => ∑ i, M (i, x) (i, y)).traceNorm ≤ M.traceNorm := by
  refine traceNorm_le_iff.2 fun B hB =>
    le_of_eq_of_le (congrArg _ ?_) (re_trace_mul_le_traceNorm ((opNorm_one_kronecker_le (l := I) B).trans hB) M)
  simp only [trace, diag_apply, one_kronecker_mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, of_apply, Finset.mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

/-! ## Adding a system in a pure state -/

/-- The bipartite vector `M`, with a further system in the state `e` on the side of the columns. -/
def pad (M : Matrix X Y ℂ) (e : Ket Z) : Matrix X (Y × Z) ℂ := of fun x p => M x p.1 * e p.2

section
variable [DecidableEq Y] {e : Ket Z} (M : Matrix X Y ℂ)

theorem pad_eq_mul (e : Ket Z) : pad M e = M * pad (1 : Op Y) e := by
  ext x p
  simp [pad, Matrix.mul_apply, Matrix.one_apply]

theorem pad_one_mul_conjTranspose (he : IsState e) : pad (1 : Op Y) e * (pad (1 : Op Y) e)ᴴ = 1 := by
  have : ∑ z, e z * starRingEnd ℂ (e z) = 1 := (sum_congr rfl fun _ _ => mul_comm _ _).trans he.braket_self
  ext y y'
  simp [pad, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite, this]

theorem opNorm_pad (he : IsState e) : (pad M e).opNorm = M.opNorm := by
  rw [pad_eq_mul, opNorm_mul_coisometry _ (pad_one_mul_conjTranspose he)]

theorem frobeniusNorm_pad (he : IsState e) : (pad M e).frobeniusNorm = M.frobeniusNorm := by
  rw [pad_eq_mul, frobeniusNorm_mul_coisometry _ (pad_one_mul_conjTranspose he)]

theorem traceNorm_pad [DecidableEq Z] (he : IsState e) : (pad M e).traceNorm = M.traceNorm := by
  rw [pad_eq_mul, traceNorm_mul_coisometry _ (pad_one_mul_conjTranspose he)]

end

/-! ## The entropy lies between the min-entropy and the max-entropy -/

variable [DecidableEq X] [DecidableEq Y] {M : Matrix X Y ℂ} {h : ℝ}

theorem le_entropy_of_opNorm_sq_le (hM : IsDensity (M * Mᴴ)) (bound : M.opNorm ^ 2 ≤ 2 ^ (-h)) :
    h ≤ vonNeumannEntropy (M * Mᴴ) := by
  let p := hM.isHermitian.eigenvalues
  have term (i : X) : p i * Real.logb 2 (p i) ≤ p i * -h := by
    rcases (hM.eigenvalues_nonneg i).eq_or_lt with (zero : 0 = p i) | pos
    · simp [← zero]
    refine mul_le_mul_of_nonneg_left ((Real.logb_le_iff_le_rpow one_lt_two pos).2 ?_) pos.le
    rw [← opNorm_self_mul_conjTranspose] at bound
    exact (le_abs_self _).trans ((hM.isHermitian.isDiagonalization.abs_le_opNorm i).trans bound)
  have total := sum_le_sum fun i (_ : i ∈ univ) => term i
  rw [← Finset.sum_mul, hM.sum_eigenvalues] at total
  rw [vonNeumannEntropy_eq_sum_eigenvalues hM.isHermitian]
  linarith

theorem entropy_le_of_traceNorm_sq_le (hM : IsDensity (M * Mᴴ)) (bound : M.traceNorm ^ 2 ≤ 2 ^ h) :
    vonNeumannEntropy (M * Mᴴ) ≤ h := by
  have hc : 0 < √(2 ^ h) := Real.sqrt_pos.2 (two_rpow_pos h)
  have sum_sqrt : ∑ i, √(hM.isHermitian.eigenvalues i) ≤ √(2 ^ h) := by
    have diag : (Mᴴᴴ * Mᴴ).IsDiagonalization hM.isHermitian.eigenvectors hM.isHermitian.eigenvalues := by
      simpa only [conjTranspose_conjTranspose] using hM.isHermitian.isDiagonalization
    rw [← traceNorm_eq_sum_sqrt diag, traceNorm_conjTranspose]
    exact Real.le_sqrt_of_sq_le bound
  -- This is log x ≤ x − 1 at x = 1 / √(p 2^h).
  have term {p : ℝ} (hp : 0 ≤ p) : -(p * Real.logb 2 p + p * h) * (Real.log 2 / 2) ≤ √p / √(2 ^ h) - p := by
    rcases hp.eq_or_lt with rfl | pos
    · simp
    have hs := Real.sqrt_pos.2 pos
    have key := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos hs hc))) hp
    rw [Real.log_inv, Real.log_mul hs.ne' hc.ne', Real.log_sqrt hp, Real.log_sqrt (two_rpow_pos h).le,
      Real.log_rpow two_pos, mul_sub, ← div_eq_mul_inv, ← div_div, Real.div_sqrt] at key
    rw [← div_mul_cancel₀ (Real.log p) (Real.log_pos one_lt_two).ne', ← Real.logb] at key
    linarith
  have total := sum_le_sum fun i (_ : i ∈ univ) => term (hM.eigenvalues_nonneg i)
  rw [← Finset.sum_mul, sum_neg_distrib, sum_add_distrib, ← Finset.sum_mul, sum_sub_distrib, ← sum_div,
    hM.sum_eigenvalues] at total
  have := nonpos_of_mul_nonpos_left (total.trans (sub_nonpos.2 ((div_le_one hc).2 sum_sqrt)))
    (half_pos (Real.log_pos one_lt_two))
  rw [vonNeumannEntropy_eq_sum_eigenvalues hM.isHermitian]
  linarith

end QuantumEntropy
