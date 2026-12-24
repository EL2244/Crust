import RankBarrier.Tools.RankRatio

/-! # Flanders's lemma and the rank ratio, for linear maps in place of matrices -/

noncomputable section

namespace RankBarrier

open Module

variable {K U U' : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']

/-- The rank of a linear map. -/
def linearRank (A : U →ₗ[K] U') : ℕ := finrank K (LinearMap.range A)

theorem linearRank_add_finrank_ker [FiniteDimensional K U] (A : U →ₗ[K] U') :
    linearRank A + finrank K (LinearMap.ker A) = finrank K U :=
  A.finrank_range_add_finrank_ker

variable [FiniteDimensional K U] [FiniteDimensional K U']

/-- The matrix of a linear map, in some fixed bases. -/
def asMatrix : (U →ₗ[K] U') ≃ₗ[K] Matrix (Fin (finrank K U')) (Fin (finrank K U)) K :=
  LinearMap.toMatrix (finBasis K U) (finBasis K U')

@[simp] theorem rank_asMatrix (A : U →ₗ[K] U') : (asMatrix A).rank = linearRank A := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (finBasis K U') (finBasis K U), asMatrix, Matrix.toLin_toMatrix, linearRank]

theorem RankRatioLE.exists_linearRank_le {V : Type} [AddCommGroup V] [Module K V] {X W : Set V} {v : ℝ}
    (h : RankRatioLE K X W v) (Ψ : V →ₗ[K] U →ₗ[K] U') {f : V} (hf : f ∈ W) :
    ∃ x ∈ X, linearRank (Ψ f) ≤ v * linearRank (Ψ x) := by
  simpa using h _ _ (asMatrix.toLinearMap ∘ₗ Ψ) f hf

/-- **Lemma 3.1(b)** for linear maps. -/
theorem flanders_linearMap [Infinite K] {A₀ A₁ : U →ₗ[K] U'} (max : ∀ τ : K, linearRank (A₀ + τ • A₁) ≤ linearRank A₀)
    {u : U} (hu : A₀ u = 0) : A₁ u ∈ LinearMap.range A₀ := by
  have comp {U₁ U₂ U₃ : Type} [AddCommGroup U₁] [Module K U₁] [FiniteDimensional K U₁] [AddCommGroup U₂] [Module K U₂]
      [FiniteDimensional K U₂] [AddCommGroup U₃] [Module K U₃] [FiniteDimensional K U₃] (A : U₂ →ₗ[K] U₃)
      (B : U₁ →ₗ[K] U₂) : asMatrix A * asMatrix B = asMatrix (A ∘ₗ B) := (LinearMap.toMatrix_comp _ _ _ A B).symm
  have zero := flanders (M₀ := asMatrix A₀) (M₁ := asMatrix A₁) (L := asMatrix (LinearMap.range A₀).mkQ)
    (R := asMatrix (LinearMap.ker A₀).subtype)
    (by rw [comp, LinearEquiv.map_eq_zero_iff]; exact LinearMap.ext fun u => (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩)
    (by rw [comp, LinearEquiv.map_eq_zero_iff]; exact LinearMap.ext fun u => u.2)
    fun τ => by simpa only [← rank_asMatrix, map_add, map_smul] using max τ
  rw [comp, comp, LinearEquiv.map_eq_zero_iff] at zero
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun zero ⟨u, hu⟩)

/-- A space of maps of rank at most `r` vanishes from the kernel to the cokernel of one map of rank at most `r`. -/
theorem exists_flanders_compression [Infinite K] {ι : Type} [Fintype ι] (A : ι → U →ₗ[K] U') {r : ℝ}
    (low : ∀ y : ι → K, linearRank (∑ l, y l • A l) ≤ r) :
    ∃ A₀ : U →ₗ[K] U', linearRank A₀ ≤ r ∧ ∀ l u, A₀ u = 0 → A l u ∈ LinearMap.range A₀ := by
  classical
  obtain ⟨y, -, max⟩ := exists_max_of_bounded Set.univ_nonempty (fun y : ι → K => linearRank (∑ l, y l • A l))
    fun _ _ => Submodule.finrank_le _
  refine ⟨_, low y, fun l u => flanders_linearMap fun τ => ?_⟩
  simpa [add_smul, Finset.sum_add_distrib] using max (fun j => y j + if j = l then τ else 0) trivial

end RankBarrier
