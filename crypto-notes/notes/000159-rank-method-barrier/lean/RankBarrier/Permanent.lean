import RankBarrier.Programs
import Shared.Algebra.MvPolynomial.Basic
import Shared.LinearAlgebra.BlockDeterminant

/-!
# The permanent and the determinant (Corollary 1.2)

A branching program, times a power of a variable `ℓ`, is a determinant. The matrix is Valiant's: the adjacency matrix of the
program, with a loop `ℓ` on each inner vertex. In place of counting cycle covers, we note that the values of the vertices
solve a triangular linear system, and read off the determinant by Cramer's rule.
-/

namespace RankBarrier

open Matrix MvPolynomial

variable {F σ τ α β : Type} [Field F] {w e m k : ℕ} {s : ℝ} {f : MvPolynomial σ F}

/-- The values `g` of the inner vertices, made homogeneous with `ℓ`, solve a system `D g = ℓ^(e-1) c` with `ℓ` on its
diagonal. The outputs of the program are linear in these values. -/
private theorem IsProgram.exists_system {T : Matrix α Unit (MvPolynomial σ F)} (h : IsProgram w e T)
    {ℓ : MvPolynomial σ F} (hℓ : IsHomogeneous ℓ 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Matrix V V (MvPolynomial σ F))
      (c g : Matrix V Unit (MvPolynomial σ F)) (r : Matrix α V (MvPolynomial σ F)) (r₀ : Matrix α Unit (MvPolynomial σ F)),
      Fintype.card V + w ≤ e * w ∧ (IsLinear D ∧ IsLinear c ∧ IsLinear r ∧ IsLinear r₀) ∧
      D.det = ℓ ^ Fintype.card V ∧ D * g = ℓ ^ (e - 1) • c ∧ T = r * g + ℓ ^ (e - 1) • r₀ := by
  induction h with
  | @layer _ M hM =>
    exact ⟨Fin 0, inferInstance, inferInstance, 0, 0, 0, 0, M, by simp, ⟨.zero, .zero, .zero, hM⟩, by simp, by simp, by simp⟩
  | @cons _ ι _ e M T card hM hT ih =>
    obtain ⟨V, _, _, D, c, g, r, r₀, size, ⟨hD, hc, hr, hr₀⟩, det, solves, output⟩ := ih
    have := Classical.decEq ι
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := by cases hT <;> exact ⟨_, rfl⟩
    refine ⟨V ⊕ ι, inferInstance, inferInstance, fromBlocks D 0 (-r) (ℓ • 1), fromRows c r₀, fromRows (ℓ • g) T,
      fromCols 0 M, 0, by rw [Fintype.card_sum]; lia,
      ⟨hD.fromBlocks .zero hr.neg (.scalar hℓ), Sum.rec hc hr₀, fun i => Sum.rec (IsLinear.zero i) (hM i), .zero⟩,
      by simp [det_fromBlocks_zero₁₂, det, pow_add], ?_, by simp [fromCols_mul_fromRows]⟩
    rw [fromBlocks_mul_fromRows, Matrix.mul_smul, solves, output]
    refine Matrix.ext fun i j => ?_
    cases i <;> simp [pow_succ', mul_assoc, mul_add]

/-- **A program with `m` layers and width `s`, padded with a variable `ℓ`, is a determinant of any order `k ≥ ms`.** -/
theorem HasProgram.exists_det (h : HasProgram m s f) (hm : 1 ≤ m) (hk : m * s ≤ k) (ℓ : σ) :
    ∃ L : Matrix (Fin k) (Fin k) (MvPolynomial σ F), IsLinear L ∧ L.det = X ℓ ^ (k - m) * f := by
  obtain ⟨w, pos, width, program⟩ := h.exists_isProgram hm
  obtain ⟨V, _, _, D, c, g, r, r₀, size, ⟨hD, hc, hr, hr₀⟩, det, solves, output⟩ :=
    program.exists_system (isHomogeneous_X F ℓ)
  have hk : m * w ≤ k := by exact_mod_cast le_trans (by gcongr) hk (a := (m * w : ℝ))
  have cramer : (fromBlocks D (-c) r r₀).det * X ℓ ^ (m - 1) = X ℓ ^ Fintype.card V * f := by
    have : fromBlocks D (-c) r r₀ * fromBlocks 1 g 0 ((X ℓ ^ (m - 1) : MvPolynomial σ F) • 1) =
        fromBlocks D 0 r (.of fun _ _ => f) := by simp [fromBlocks_multiply, solves, output]
    simpa [det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det] using congrArg Matrix.det this
  -- Add isolated vertices until there are `k`.
  obtain ⟨t, rfl⟩ : ∃ t, k = Fintype.card V + 1 + t := Nat.exists_eq_add_of_le (by omega)
  have index : Fin (Fintype.card V + 1 + t) ≃ (V ⊕ Unit) ⊕ Fin t := Fintype.equivOfCardEq (by simp)
  refine ⟨(fromBlocks (fromBlocks D (-c) r r₀) 0 0 ((X ℓ : MvPolynomial σ F) • 1)).submatrix index index, fun i j =>
    (hD.fromBlocks hc.neg hr hr₀).fromBlocks .zero .zero (.scalar (isHomogeneous_X F ℓ)) _ _, ?_⟩
  have degrees : Fintype.card V + 1 + t - m + (m - 1) = Fintype.card V + t := by
    have := Nat.le_mul_of_pos_right m pos
    omega
  refine mul_right_cancel₀ (pow_ne_zero (m - 1) (X_ne_zero ℓ)) ?_
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, mul_right_comm, cramer, mul_right_comm _ f (X ℓ ^ _), ← pow_add,
    degrees]
  simp [pow_add, mul_right_comm]

theorem HasProgram.rename (h : HasProgram m s f) (x : σ → τ) : HasProgram m s (rename x f) := by
  obtain ⟨w, layers, i, j, width, length, linear, rfl⟩ := h
  refine ⟨w, layers.map (MvPolynomial.rename x).toRingHom.mapMatrix, i, j, width, by simpa using length,
    List.forall_mem_map.2 fun M hM i j => (linear M hM i j).rename_isHomogeneous, ?_⟩
  rw [← map_list_prod]
  rfl

/-- Easy cones pass through linear maps. -/
theorem IsEasyCone.image {a : ℕ} {δ v : ℝ} {W X : Set (AddMonoidAlgebra F α)} {Easy : AddMonoidAlgebra F α → Prop}
    (h : IsEasyCone a δ W Easy X v) (π : AddMonoidAlgebra F α →ₗ[F] AddMonoidAlgebra F β) :
    IsEasyCone a δ (π '' W) (fun g => ∃ f, Easy f ∧ π f = g) (π '' X) v where
  subspace := let ⟨S, _, e⟩ := h.subspace; ⟨S.map π, inferInstance, e ▸ rfl⟩
  isCone := h.isCone.image π
  subset := Set.image_mono h.subset
  one_le := h.one_le
  ratio := h.ratio.image π
  easy _ hg := ((image_sums π).superset hg).imp fun f hf => ⟨h.easy f hf.1, hf.2⟩

/-- **Corollary 1.2.** Apply Theorem 1.1 to the matrix `g ↦ N(ℓ^(k-m) g)` on the forms of degree `m` in `m²` variables. -/
theorem permanent : Statements.Permanent := by
  intro F _ _ m k a δ hm ha hδ hδ' hk σ x ℓ N
  have index : Fin m × Fin m ≃ Fin (m * m) := Fintype.equivOfCardEq (by simp)
  let name (i : Fin (m * m)) : σ := x (index.symm i).1 (index.symm i).2
  let pad := LinearMap.mulLeft F (X ℓ ^ (k - m) : MvPolynomial σ F) ∘ₗ (rename name).toLinearMap
  have cone := isEasyCone_programs (F := F) (n := m * m) ⟨Nat.mul_pos (by omega) (by omega), hm, ha, hδ, hδ'⟩
  obtain ⟨_, -, ⟨f, program, rfl⟩, large⟩ := (cone.image pad).barrier ha hδ hδ' N
  obtain ⟨L, linear, det⟩ := (program.rename name).exists_det (k := k) (by omega) (by push_cast; linarith) ℓ
  refine ⟨L, linear, det ▸ large _ ⟨∑ π : Equiv.Perm (Fin m), ∏ i, X (index (π i, i)), ?_, ?_⟩⟩
  · refine IsHomogeneous.sum _ _ _ fun π _ => ?_
    simpa using IsHomogeneous.prod .univ _ _ fun i _ => isHomogeneous_X F (index (π i, i))
  · exact congrArg (X ℓ ^ (k - m) * ·) (by simp [Matrix.permanent, name])

end RankBarrier
