import Froberg.Dual.Semicontinuity
/-!
# Adding a row and a column

Let `c` be an infinite matrix whose entry at (a, b) is the map ∑ᵢ c a b i • Lᵢ. We follow the kernel of its upper left
corner as a column and a row are added.
-/
namespace Froberg.Dual
open Module
open Filter (cofinite)
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']
variable {σ : Type} [Fintype σ] (L : σ → M →ₗ[F] M')

/-- The first `p` entries of a row, as a map on sequences. -/
def row (p : ℕ) (r : ℕ → σ → F) : (ℕ → M) →ₗ[F] M' where
  toFun φ := ∑ b ∈ Finset.range p, ∑ i, r b i • L i (φ b)
  map_add' φ ψ := by simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' t φ := by simp [Finset.smul_sum, smul_comm t]

theorem row_apply (p : ℕ) (r : ℕ → σ → F) (φ : ℕ → M) :
    row L p r φ = ∑ b ∈ Finset.range p, ∑ i, r b i • L i (φ b) := rfl

theorem row_succ_of_eq_zero (p : ℕ) (r : ℕ → σ → F) {φ : ℕ → M} (h : φ p = 0) : row L (p + 1) r φ = row L p r φ := by
  simp [row_apply, Finset.sum_range_succ, h]

/-- The kernel of the submatrix formed by the first `p` columns and the first `q` rows. -/
def cornerKernel (T : Submodule F M) (c : ℕ → ℕ → σ → F) (p q : ℕ) : Submodule F (ℕ → M) :=
  jointKernel (supportedOn (Finset.range p) T) fun a : Fin q => row L p (c a.1)

theorem mem_cornerKernel {L : σ → M →ₗ[F] M'} {T : Submodule F M} {c : ℕ → ℕ → σ → F} {p q : ℕ} {φ : ℕ → M} :
    φ ∈ cornerKernel L T c p q ↔ (∀ b, φ b ∈ T) ∧ (∀ b, p ≤ b → φ b = 0) ∧ ∀ a < q, row L p (c a) φ = 0 := by
  simp [cornerKernel, mem_jointKernel, mem_supportedOn, Fin.forall_iff, and_assoc]

instance (T : Submodule F M) [FiniteDimensional F T] (c : ℕ → ℕ → σ → F) (p q : ℕ) :
    FiniteDimensional F (cornerKernel L T c p q) := Submodule.finiteDimensional_of_le (jointKernel_le _ _)

theorem cornerKernel_le_add_column (T : Submodule F M) (c : ℕ → ℕ → σ → F) (p q : ℕ) :
    cornerKernel L T c p q ≤ cornerKernel L T c (p + 1) q := fun φ hφ => by
  obtain ⟨entries, support, rows⟩ := mem_cornerKernel.1 hφ
  exact mem_cornerKernel.2 ⟨entries, fun b hb => support b (by omega),
    fun a ha => (row_succ_of_eq_zero L p _ (support p le_rfl)).trans (rows a ha)⟩

theorem cornerKernel_remove_column (T : Submodule F M) (c : ℕ → ℕ → σ → F) (p q : ℕ) :
    cornerKernel L T c (p + 1) q ⊓ LinearMap.ker (LinearMap.proj p : (ℕ → M) →ₗ[F] M) = cornerKernel L T c p q := by
  refine le_antisymm (fun φ hφ => ?_)
    (le_inf (cornerKernel_le_add_column L T c p q) fun φ hφ => (mem_cornerKernel.1 hφ).2.1 p le_rfl)
  obtain ⟨entries, support, rows⟩ := mem_cornerKernel.1 (Submodule.mem_inf.1 hφ).1
  have last : φ p = 0 := hφ.2
  refine mem_cornerKernel.2 ⟨entries, fun b hb => ?_,
    fun a ha => (row_succ_of_eq_zero L p _ last).symm.trans (rows a ha)⟩
  rcases Nat.eq_or_lt_of_le hb with rfl | e
  exacts [last, support b e]

theorem cornerKernel_add_row (T : Submodule F M) (c : ℕ → ℕ → σ → F) (p q : ℕ) :
    cornerKernel L T c p (q + 1) = cornerKernel L T c p q ⊓ LinearMap.ker (row L p (c q)) := by
  ext φ
  rw [Submodule.mem_inf, mem_cornerKernel, mem_cornerKernel, LinearMap.mem_ker, Nat.forall_lt_succ_right, and_assoc,
    and_assoc]

/-- The new row may be chosen freely. -/
theorem cornerKernel_new_row (T : Submodule F M) (c : ℕ → ℕ → σ → F) (p q : ℕ) (r : ℕ → σ → F) :
    cornerKernel L T (Function.update c q r) p (q + 1) = cornerKernel L T c p q ⊓ LinearMap.ker (row L p r) := by
  have e : cornerKernel L T (Function.update c q r) p q = cornerKernel L T c p q :=
    congrArg (jointKernel _) (funext fun a => by rw [Function.update_of_ne (Nat.ne_of_lt a.2)])
  rw [cornerKernel_add_row, Function.update_self, e]

/-- A general matrix on the line through `c₁` and `c₂` is as good as `c₁` in one corner, and as `c₂` in another. -/
theorem exists_best_for_two_corners [Infinite F] (T : Submodule F M) [FiniteDimensional F T] (c₁ c₂ : ℕ → ℕ → σ → F)
    (p q p' q' : ℕ) : ∃ c, dim (cornerKernel L T c p q) ≤ dim (cornerKernel L T c₁ p q) ∧
      dim (cornerKernel L T c p' q') ≤ dim (cornerKernel L T c₂ p' q') := by
  have h : ∀ p q (s₀ : F), ∀ᶠ s : F in cofinite, dim (cornerKernel L T (c₁ + s • (c₂ - c₁)) p q) ≤
      dim (cornerKernel L T (c₁ + s₀ • (c₂ - c₁)) p q) := fun p q s₀ =>
    eventually_dim_jointKernel_le _ (fun s (a : Fin q) => row L p ((c₁ + s • (c₂ - c₁)) a))
      (fun a φ _ => (IsPolynomial.line (row L p (c₁ a) φ) (row L p ((c₂ - c₁) a) φ)).congr fun s => by
        simp [row_apply, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]) s₀
  obtain ⟨s, left, right⟩ := ((h p q 0).and (h p' q' 1)).exists
  rw [zero_smul, add_zero] at left
  rw [one_smul, add_sub_cancel] at right
  exact ⟨_, left, right⟩

/-- Let k₀, k₁, k₂ and k₃ be the least kernel dimensions of a corner, of that corner with one more column, with one
more row, and with both. Then k₀ + k₃ ≤ k₁ + k₂. If equality holds and the maps shrink no subspace by more than `b`,
then k₃ ≤ k₀ + b. -/
theorem corner_differences (T : Submodule F M) [FiniteDimensional F T] {b : ℝ}
    (h : ∀ P : Submodule F M, P ≤ T → dim P ≤ dim (lowerOnce L P) + b) (c : ℕ → ℕ → σ → F) (p q : ℕ) {k₀ k₁ k₂ k₃ : ℝ}
    (h0 : k₀ ≤ dim (cornerKernel L T c p q)) (h1 : dim (cornerKernel L T c (p + 1) q) ≤ k₁)
    (h2 : dim (cornerKernel L T c p (q + 1)) ≤ k₂) (h3 : ∀ c, k₃ ≤ dim (cornerKernel L T c (p + 1) (q + 1))) :
    k₀ + k₃ ≤ k₁ + k₂ ∧ (k₁ + k₂ ≤ k₀ + k₃ → k₃ ≤ k₀ + b) := by
  classical
  -- The column adds the space P of last entries of kernel vectors. The row removes its own image.
  have column := dim_split (cornerKernel L T c (p + 1) q) (LinearMap.proj p : (ℕ → M) →ₗ[F] M)
  rw [cornerKernel_remove_column] at column
  have removed := dim_split (cornerKernel L T c p q) (row L p (c q))
  rw [← cornerKernel_add_row] at removed
  -- Let `R x` be the new row, with `x` as its last entry.
  obtain ⟨R, hR, completed⟩ : ∃ R : (σ → F) → (ℕ → M) →ₗ[F] M',
      (∀ x φ, R x φ = row L p (c q) φ + ∑ i, x i • L i (φ p)) ∧
      ∀ x, k₃ + dim ((cornerKernel L T c (p + 1) q).map (R x)) ≤ dim (cornerKernel L T c (p + 1) q) := by
    refine ⟨fun x => row L (p + 1) (Function.update (c q) p x), fun x φ => ?_, fun x => ?_⟩
    · simp only [row_apply, Finset.sum_range_succ, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun a ha => by
        rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.1 ha))]
    · rw [dim_split (cornerKernel L T c (p + 1) q) (row L (p + 1) (Function.update (c q) p x)), ← cornerKernel_new_row]
      exact add_le_add (h3 _) le_rfl
  have larger : ∀ x, (cornerKernel L T c p q).map (row L p (c q)) ≤ (cornerKernel L T c (p + 1) q).map (R x) := by
    rintro x _ ⟨φ, hφ, rfl⟩
    refine ⟨φ, cornerKernel_le_add_column L T c p q hφ, ?_⟩
    have e : φ p = 0 := (mem_cornerKernel.1 (show φ ∈ cornerKernel L T c p q from hφ)).2.1 p le_rfl
    simp only [hR, e, map_zero, smul_zero, Finset.sum_const_zero, add_zero]
  have removes_more := dim_mono (larger 0)
  have both := completed 0
  refine ⟨by linarith, fun equality => ?_⟩
  -- In the case of equality, no choice of `x` enlarges the image of the row.
  have same : ∀ x, ∀ φ ∈ cornerKernel L T c (p + 1) q, R x φ ∈ (cornerKernel L T c p q).map (row L p (c q)) := by
    intro x φ hφ
    have := completed x
    rw [eq_of_le_of_dim_le (larger x) (by linarith)]
    exact Submodule.mem_map_of_mem hφ
  -- So that image contains the images of P, whose dimension is at least dim P - b.
  have shrinks := h ((cornerKernel L T c (p + 1) q).map (LinearMap.proj p : (ℕ → M) →ₗ[F] M)) (by
    rintro _ ⟨φ, hφ, rfl⟩
    exact hφ.1.1 p)
  have contains : dim (lowerOnce L ((cornerKernel L T c (p + 1) q).map (LinearMap.proj p : (ℕ → M) →ₗ[F] M))) ≤
      dim ((cornerKernel L T c p q).map (row L p (c q))) := by
    refine dim_mono (lowerOnce_le ?_)
    rintro i _ ⟨φ, hφ, rfl⟩
    simpa [hR, Pi.single_apply] using sub_mem (same (Pi.single i 1) φ hφ) (same 0 φ hφ)
  linarith

/-- A square corner is a finite matrix. -/
theorem dim_ker_le_cornerKernel (T : Submodule F M) [FiniteDimensional F T] (c : ℕ → ℕ → σ → F) (ρ : ℕ) :
    dim (vectors (Fin ρ) T ⊓ LinearMap.ker (matrixOf (fun i (a b : Fin ρ) => c a.1 b.1 i) L)) ≤
      dim (cornerKernel L T c ρ ρ) := by
  refine le_trans (dim_mono fun φ hφ => ?_) (dim_map_le _ (LinearMap.funLeft F M (Fin.val : Fin ρ → ℕ)))
  refine ⟨fun a => if h : a < ρ then φ ⟨a, h⟩ else 0,
    mem_cornerKernel.2 ⟨fun a => ?_, fun a ha => dite_eq_right ha.not_gt, fun a ha => ?_⟩, funext fun a => dite_eq_left a.2⟩
  · split_ifs
    exacts [mem_vectors.1 hφ.1 _, T.zero_mem]
  · rw [row_apply, Finset.sum_range, Finset.sum_comm]
    simp only [Fin.is_lt, dite_true]
    exact congrFun (LinearMap.mem_ker.1 hφ.2) ⟨a, ha⟩

end Froberg.Dual
