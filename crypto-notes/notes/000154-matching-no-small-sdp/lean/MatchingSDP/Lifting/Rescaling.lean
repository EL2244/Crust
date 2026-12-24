import MatchingSDP.Definitions
import Shared.LinearAlgebra.MatrixFunctions
import Shared.LinearAlgebra.MeanValue

/-!
# Rescaling a psd factorization (Lemma 5.9)

This is the only place where the order `r` of the matrices enters the lower bound: it becomes a bound on their traces.
We change the basis so that a matrix of largest determinant in the convex hull of the `A i` becomes the identity. The
paper takes a factorization of least size to make that determinant positive. Here a small multiple of the identity is
added to the `A i` as one more member, so any factorization will do.
-/

namespace MatchingSDP

open Matrix Filter Topology

section
variable {m ι : Type} [Fintype m] [DecidableEq m]

/-- If moving from the identity toward `A` does not raise the determinant, then `tr A` is at most the order of `A`. The
difference of these two numbers is the derivative of the determinant. -/
theorem trace_le_of_det_le_one {A : Matrix m m ℝ} (hA : A.IsHermitian)
    (h : ∀ α : ℝ, 0 < α → α < 1 → ((1 - α) • 1 + α • A).det ≤ 1) : A.trace ≤ Fintype.card m := by
  have diag := hA.isDiagonalization
  have derivative : HasDerivAt (fun α => ∏ k, (1 - α + α * hA.eigenvalues k)) (A.trace - Fintype.card m) 0 := by
    refine (HasDerivAt.fun_finsetProd (f' := fun k => hA.eigenvalues k - 1) fun k _ => ?_).congr_deriv ?_
    · differentiate
      ring
    · simp [diag.trace_eq]
  refine sub_nonpos.1 (derivative.nonpos_of_eventually_le ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with α pos lt
  simpa [((isDiagonalization_smul_one diag.1 (1 - α)).add (diag.smul α)).det_eq] using h α pos lt

/-- In the basis in which a mixture `M` of largest determinant is the identity, the trace of every `A i` is at most
its order. -/
theorem exists_balancing_mixture [Fintype ι] {A : ι → Matrix m m ℝ} (psd : ∀ i, (A i).PosSemidef) {i₀ : ι}
    (definite : (A i₀).PosDef) :
    ∃ M ∈ convexHull ℝ (Set.range A), M.PosDef ∧ ∀ i, (M.sqrt⁻¹ * A i * M.sqrt⁻¹).trace ≤ Fintype.card m := by
  have vertex (i) : A i ∈ convexHull ℝ (Set.range A) := subset_convexHull ℝ _ ⟨i, rfl⟩
  obtain ⟨M, mem, max⟩ := ((Set.finite_range A).isCompact_convexHull ℝ).exists_isMaxOn ⟨_, vertex i₀⟩
    continuous_id'.matrix_det.continuousOn
  rw [isMaxOn_iff] at max
  have cone : Convex ℝ {M : Matrix m m ℝ | M.PosSemidef} := fun _ hX _ hY _ _ ha hb _ =>
    (PosSemidef.smul hX ha).add (PosSemidef.smul hY hb)
  have hM : M.PosSemidef := convexHull_min (Set.range_subset_iff.2 psd) cone mem
  replace hM : M.PosDef := hM.posDef_iff_det_ne_zero.2 (definite.det_pos.trans_le (max _ (vertex i₀))).ne'
  refine ⟨M, mem, hM, fun i => ?_⟩
  have one := hM.inv_sqrt_conj
  have hN := hM.posDef_sqrt.inv
  generalize M.sqrt⁻¹ = N at one hN
  have conj := (psd i).conjTranspose_mul_mul_same N
  rw [hN.isHermitian] at conj
  refine trace_le_of_det_le_one conj.isHermitian fun α pos lt => ?_
  calc ((1 - α) • 1 + α • (N * A i * N)).det = (N * ((1 - α) • M + α • A i) * N).det := by simp [mul_add, add_mul, one]
    _ ≤ (N * M * N).det := by
      have : 0 < N.det := hN.det_pos
      simp only [det_mul]
      gcongr
      exact max _ (convex_convexHull ℝ _ mem (vertex i) (by linarith) pos.le (sub_add_cancel 1 α))
    _ = 1 := by rw [one, det_one]

end

/-- **Lemma 5.9.** A psd factorization of size `r` of a matrix with entries at most `μ` can be chosen with
`tr (A i) ≤ r` and `tr (B j) ≤ μ`. -/
theorem HasPsdFactorization.rescale {ι κ : Type} [Finite ι] [Finite κ] {S : Matrix ι κ ℝ} {r : ℕ} {μ : ℝ}
    (h : HasPsdFactorization S r) (hμ : 0 < μ) (le : ∀ i j, S i j ≤ μ) :
    ∃ (A : ι → Matrix (Fin r) (Fin r) ℝ) (B : κ → Matrix (Fin r) (Fin r) ℝ),
      (∀ i, (A i).PosSemidef ∧ (A i).trace ≤ r) ∧ (∀ j, (B j).PosSemidef ∧ (B j).trace ≤ μ) ∧
      ∀ i j, S i j = (A i * B j).trace := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨A, B, hA, hB, hS⟩ := h
  -- The family `A'` has the extra member `δ • 1`, whose entries `tr (δ B j)` are at most `μ` as well.
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hμ (∑ j, (B j).trace)
  let A' (o : Option ι) := o.elim (δ • 1) A
  have definite : (A' none).PosDef := PosDef.one.smul hδ
  have le' (j) : ∀ o, (A' o * B j).trace ≤ μ
    | some i => (hS i j).symm.trans_le (le i j)
    | none => by
      have := Finset.single_le_sum (fun j _ => (hB j).trace_nonneg) (Finset.mem_univ j)
      simpa [A', mul_comm δ] using (mul_le_mul_of_nonneg_right this hδ.le).trans small.le
  obtain ⟨M, mem, hM, balanced⟩ := exists_balancing_mixture (A := A') (Option.rec definite.posSemidef hA) definite
  have hR := hM.posDef_sqrt
  have conj {N X : Matrix (Fin r) (Fin r) ℝ} (hN : N.PosDef) (hX : X.PosSemidef) : (N * X * N).PosSemidef := by
    simpa only [hN.isHermitian.eq] using hX.conjTranspose_mul_mul_same N
  refine ⟨fun i => M.sqrt⁻¹ * A i * M.sqrt⁻¹, fun j => M.sqrt * B j * M.sqrt,
    fun i => ⟨conj hR.inv (hA i), ?_⟩, fun j => ⟨conj hR (hB j), ?_⟩, fun i j => ?_⟩
  · simpa [A'] using balanced (some i)
  · rw [trace_mul_cycle, hM.posSemidef.sqrt_mul_self]
    exact convexHull_min (Set.range_subset_iff.2 (le' j))
      (convex_halfSpace_le (traceLinearMap (Fin r) ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (B j)).isLinear μ) mem
  · simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hR.isUnit_det]
    rw [hS, trace_mul_comm M.sqrt⁻¹]
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ hR.isUnit_det, mul_one]

end MatchingSDP
