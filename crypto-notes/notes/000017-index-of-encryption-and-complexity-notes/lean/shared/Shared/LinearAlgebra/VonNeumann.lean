import Shared.LinearAlgebra.TraceNorm
import Shared.LinearAlgebra.MinMax

/-! # Sorted singular values, and von Neumann's trace inequality

A matrix is a nonnegative combination of layers, where layer `k` has operator norm at most `1` and trace norm at most
`k`, and its coefficient is the gap between two successive singular values. For layers the trace inequality is the
duality of these two norms, and it extends to all matrices one factor at a time. -/

noncomputable section

open Finset RCLike

namespace Matrix

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [DecidableEq n] {k N : ℕ}

/-! ## The sorted list -/

@[simp] theorem nthSingularValue_nonneg (A : Matrix m n 𝕜) (k : ℕ) : 0 ≤ A.nthSingularValue k :=
  LinearMap.singularValues_nonneg _ k

positivity_lemma nthSingularValue_nonneg

theorem nthSingularValue_of_card_le (A : Matrix m n 𝕜) (h : Fintype.card n ≤ k) : A.nthSingularValue k = 0 :=
  LinearMap.singularValues_of_finrank_le _ (finrank_euclideanSpace.trans_le h)

theorem nthSingularValue_anti (A : Matrix m n 𝕜) : Antitone A.nthSingularValue := LinearMap.singularValues_antitone _

private theorem eigenvalues₀_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) {T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n}
    (hT : T.IsSymmetric) (h : toEuclideanLin A = T) : hA.eigenvalues₀ = hT.eigenvalues finrank_euclideanSpace := by
  subst h; rfl

theorem nthSingularValue_eq_sqrt (A : Matrix m n 𝕜) (k : ℕ) : A.nthSingularValue k = √((Aᴴ * A).nthEigenvalue k) := by
  have := Classical.decEq m
  obtain hk | hk := le_or_gt (Fintype.card n) k
  · rw [nthSingularValue_of_card_le A hk, nthEigenvalue_of_card_le _ hk, Real.sqrt_zero]
  have e : toEuclideanLin (Aᴴ * A) = (toEuclideanLin A).adjoint ∘ₗ toEuclideanLin A := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, toLpLin_mul_same]
  rw [(isHermitian_conjTranspose_mul_self A).nthEigenvalue_eq_eigenvalues₀ ⟨k, hk⟩,
    eigenvalues₀_eq _ (toEuclideanLin A).isSymmetric_adjoint_comp_self e]
  exact (toEuclideanLin A).singularValues_of_lt finrank_euclideanSpace hk

theorem exists_equiv_nthSingularValue (A : Matrix m n 𝕜) :
    ∃ e : n ≃ Fin (Fintype.card n), ∀ j, A.singularValues j = A.nthSingularValue (e j) := by
  obtain ⟨e, he⟩ := (isHermitian_conjTranspose_mul_self A).isDiagonalization.exists_equiv_nthEigenvalue
  exact ⟨e.symm, fun j => by rw [nthSingularValue_eq_sqrt, ← he, e.apply_symm_apply, singularValues]⟩

theorem sum_range_nthSingularValue (A : Matrix m n 𝕜) (hN : Fintype.card n ≤ N) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ k ∈ Finset.range N, f (A.nthSingularValue k) = ∑ j, f (A.singularValues j) := by
  rw [← sum_subset (range_subset_range.2 hN) fun k _ hk => by rw [nthSingularValue_of_card_le A (by simpa using hk), hf]]
  simp only [nthSingularValue_eq_sqrt]
  exact (isHermitian_conjTranspose_mul_self A).sum_range_nthEigenvalue fun x => f (√x)

/-- The largest singular value is the operator norm. -/
theorem nthSingularValue_zero (A : Matrix m n 𝕜) : A.nthSingularValue 0 = A.opNorm := by
  obtain ⟨e, he⟩ := exists_equiv_nthSingularValue A
  refine le_antisymm ?_ ((opNorm_le_iff_singularValues_le (nthSingularValue_nonneg A 0)).2 fun j =>
    (he j).trans_le (nthSingularValue_anti A (Nat.zero_le _)))
  obtain h | h := Nat.eq_zero_or_pos (Fintype.card n)
  · exact (nthSingularValue_of_card_le A h.le).trans_le (opNorm_nonneg A)
  · simpa only [he, e.apply_symm_apply] using singularValues_le_opNorm A (e.symm ⟨0, h⟩)

theorem nthSingularValue_le_opNorm (A : Matrix m n 𝕜) (k : ℕ) : A.nthSingularValue k ≤ A.opNorm :=
  nthSingularValue_zero A ▸ nthSingularValue_anti A k.zero_le

/-! ## Layers -/

/-- The singular values of a layer: `k` ones, followed by zeros. -/
private def step (k i : ℕ) : ℝ := if i < k then 1 else 0

private theorem step_nonneg (k i : ℕ) : 0 ≤ step k i := by unfold step; split_ifs <;> norm_num

private theorem step_mul_step (j k i : ℕ) : step j i * step k i = step (min j k) i := by
  simp only [step, lt_min_iff, ite_and, ite_mul, one_mul, zero_mul]

private theorem sum_step (k N : ℕ) : ∑ i ∈ Finset.range N, step k i = (min k N : ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, step]
    split_ifs
    · rw [show min k (N + 1) = min k N + 1 by omega, Nat.cast_succ]
    · rw [show min k (N + 1) = min k N by omega, add_zero]

private theorem sum_gaps (s : ℕ → ℝ) (i N : ℕ) :
    ∑ k ∈ Finset.range N, (s k - s (k + 1)) * step (k + 1) i = s i - s (max i N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, step]
    split_ifs
    · rw [show max i (N + 1) = N + 1 by omega, show max i N = N by omega]; ring
    · rw [show max i (N + 1) = max i N by omega]; ring

private theorem nthSingularValue_eq_sum (A : Matrix m n 𝕜) (hN : Fintype.card n ≤ N) (i : ℕ) : A.nthSingularValue i =
    ∑ k ∈ Finset.range N, (A.nthSingularValue k - A.nthSingularValue (k + 1)) * step (k + 1) i := by
  rw [sum_gaps, nthSingularValue_of_card_le A (le_max_of_le_right hN), sub_zero]

private theorem exists_layers (A : Matrix m n 𝕜) (hN : Fintype.card n ≤ N) : ∃ T : ℕ → Matrix m n 𝕜,
    (∀ k, (T k).opNorm ≤ 1) ∧ (∀ k, (T k).traceNorm ≤ k) ∧
    A = ∑ k ∈ Finset.range N, (A.nthSingularValue k - A.nthSingularValue (k + 1)) • T (k + 1) := by
  obtain ⟨e, he⟩ := exists_equiv_nthSingularValue A
  obtain ⟨U, V, h⟩ := exists_isSVD A
  have (k : ℕ) : ∃ T : Matrix m n 𝕜, T.IsSVD U (fun j => step k (e j)) V :=
    ⟨_, h.left, h.right, fun _ => step_nonneg _ _, rfl⟩
  choose T hT using this
  refine ⟨T, fun k => ((hT k).opNorm_le_iff zero_le_one).2 fun j => ?_, fun k => ?_, ?_⟩
  · unfold step; split_ifs <;> norm_num
  · calc _ = ∑ j ∈ univ.filter (A.singularValues · ≠ 0), step k (e j) :=
          (hT k).traceNorm_eq.trans (sum_subtype _ (by simp) fun j => step k (e j)).symm
      _ ≤ ∑ j, step k (e j) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => step_nonneg _ _
      _ = (min k (Fintype.card n) : ℕ) := by
          rw [e.sum_comp fun i => step k i, Fin.sum_univ_eq_sum_range (step k), sum_step]
      _ ≤ k := Nat.cast_le.2 (min_le_left _ _)
  · ext a b
    simp only [h.apply_eq, Matrix.sum_apply, smul_apply, (hT _).apply_eq, real_smul_eq_coe_mul, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [he, nthSingularValue_eq_sum A hN (e j), ofReal_sum, Finset.sum_mul]
    simp only [ofReal_mul, mul_assoc]

/-- A bound that is linear in the singular values extends from layers to all matrices. -/
private theorem of_layers (A : Matrix m n 𝕜) (M : Matrix n m 𝕜) (hN : Fintype.card n ≤ N) (y : ℕ → ℝ)
    (h : ∀ k ≤ N, ∀ P : Matrix m n 𝕜, P.opNorm ≤ 1 → P.traceNorm ≤ k →
      ‖(P * M).trace‖ ≤ ∑ i ∈ Finset.range N, step k i * y i) :
    ‖(A * M).trace‖ ≤ ∑ i ∈ Finset.range N, A.nthSingularValue i * y i := by
  obtain ⟨T, h₁, h₂, e⟩ := exists_layers A hN
  rw [congrArg (· * M) e, Matrix.sum_mul, trace_sum,
    sum_congr rfl fun i _ => (congrArg (· * y i) (nthSingularValue_eq_sum A hN i)).trans (Finset.sum_mul _ _ _), sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  have gap := sub_nonneg.2 (nthSingularValue_anti A (Nat.le_add_right k 1))
  rw [Matrix.smul_mul, trace_smul, norm_smul, Real.norm_of_nonneg gap]
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h (k + 1) (mem_range.1 hk) _ (h₁ _) (h₂ _)) gap

/-! ## The trace inequalities -/

variable [DecidableEq l] [DecidableEq m]

/-- Von Neumann's trace inequality. -/
theorem norm_trace_mul_le_sum_nthSingularValue (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) (hm : Fintype.card m ≤ N)
    (hn : Fintype.card n ≤ N) :
    ‖(A * B).trace‖ ≤ ∑ i ∈ Finset.range N, A.nthSingularValue i * B.nthSingularValue i := by
  refine of_layers A B hn _ fun j hj P hP hP' => ?_
  rw [trace_mul_comm]
  simp only [mul_comm (step j _)]
  refine of_layers B P hm _ fun k hk Q hQ hQ' => ?_
  simp only [step_mul_step, sum_step]
  rw [min_eq_left (min_le_of_left_le hk), Nat.cast_min]
  refine le_min ?_ ((norm_trace_mul_le_traceNorm hQ P).trans hP')
  rw [trace_mul_comm]
  exact (norm_trace_mul_le_traceNorm hP Q).trans hQ'

/-- Von Neumann's trace inequality for three factors. -/
theorem norm_trace_mul_mul_le_sum_nthSingularValue (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (C : Matrix n l 𝕜)
    (hl : Fintype.card l ≤ N) (hm : Fintype.card m ≤ N) (hn : Fintype.card n ≤ N) : ‖(A * (B * C)).trace‖ ≤
      ∑ i ∈ Finset.range N, A.nthSingularValue i * (B.nthSingularValue i * C.nthSingularValue i) := by
  refine of_layers A _ hm _ fun a ha P hP hP' => ?_
  rw [trace_mul_comm, Matrix.mul_assoc]
  refine (of_layers B _ hn (fun i => C.nthSingularValue i * step a i) fun b _ Q hQ hQ' => ?_).trans_eq
    (sum_congr rfl fun _ _ => by ring)
  rw [trace_mul_comm, Matrix.mul_assoc]
  refine (of_layers C _ hl (fun i => step a i * step b i) fun c hc R hR hR' => ?_).trans_eq
    (sum_congr rfl fun _ _ => by ring)
  simp only [step_mul_step, sum_step]
  rw [min_eq_left (min_le_of_left_le hc), Nat.cast_min, Nat.cast_min]
  refine le_min ?_ (le_min ?_ ?_)
  · rw [trace_mul_comm]
    exact (norm_trace_mul_le_traceNorm (opNorm_mul_le_one hP hQ) R).trans hR'
  · rw [← Matrix.mul_assoc, trace_mul_cycle]
    exact (norm_trace_mul_le_traceNorm (opNorm_mul_le_one hQ hR) P).trans hP'
  · rw [← Matrix.mul_assoc]
    exact (norm_trace_mul_le_traceNorm (opNorm_mul_le_one hR hP) Q).trans hQ'

end Matrix
