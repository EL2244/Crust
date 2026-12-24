import RankBarrier.Tools.LinearMaps

/-!
# The rank ratio applies to matrices over any extension field (Lemma 5.3)

The Nullstellensatz specializes the matrices to an extension of finite degree `k`. Restricting scalars to `F` then multiplies
all ranks by `k`, which leaves their ratios alone.
-/

namespace RankBarrier

open Module Matrix

variable {F K ι m n : Type} [Field F] [Field K] [Fintype ι] [Fintype m] [Fintype n]

section Algebra

variable [Algebra F K]

/-- The rank ratio holds for matrices over an extension of finite degree. -/
private theorem RankRatioLE.finite_extension [FiniteDimensional F K] {V : Type} [AddCommGroup V] [Module F V] {X : Set V}
    {v : ℝ} (ratio : RankRatioLE F X .univ v) (Ψ : V →ₗ[F] Matrix m n K) (f : V) :
    ∃ x ∈ X, (Ψ f).rank ≤ v * (Ψ x).rank := by
  let T : V →ₗ[F] (n → K) →ₗ[F] m → K := mulVecBilin F F ∘ₗ Ψ
  have rank (f : V) : linearRank (T f) = finrank F K * (Ψ f).rank :=
    (finrank_mul_finrank F K (LinearMap.range (Ψ f).mulVecLin)).symm
  obtain ⟨x, hx, le⟩ := ratio.exists_linearRank_le T (Set.mem_univ f)
  rw [rank, rank, Nat.cast_mul, Nat.cast_mul, mul_left_comm] at le
  exact ⟨x, hx, le_of_mul_le_mul_left le (Nat.cast_pos.2 finrank_pos)⟩

/-- Some specialization to an extension of finite degree keeps the rank of a given combination `f`, and raises no other. It
is the quotient by a maximal ideal of the algebra that the entries and the inverse of a largest minor generate. -/
private theorem exists_specialization (A : ι → Matrix m n K) (f : ι → F) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L) (B : ι → Matrix m n L),
      (∑ l, f l • A l).rank ≤ (∑ l, f l • B l).rank ∧ ∀ x : ι → F, (∑ l, x l • B l).rank ≤ (∑ l, x l • A l).rank := by
  obtain ⟨r, c, minor⟩ := le_rank_iff_exists_minor.1 (le_refl (∑ l, f l • A l).rank)
  obtain ⟨R, _, inverse, entries⟩ : ∃ R : Subalgebra F K, Algebra.FiniteType F R ∧
      ((∑ l, f l • A l).submatrix r c).det⁻¹ ∈ R ∧ ∀ l i j, A l i j ∈ R :=
    ⟨Algebra.adjoin F (insert _ (.range fun x : ι × m × n => A x.1 x.2.1 x.2.2)),
      .adjoin_of_finite ((Set.finite_range _).insert _), Algebra.subset_adjoin (Set.mem_insert _ _),
      fun l i j => Algebra.subset_adjoin (.inr ⟨(l, i, j), rfl⟩)⟩
  obtain ⟨I, _⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field I
  let M (x : ι → F) : Matrix m n R := .of fun i j => ∑ l, x l • ⟨A l i j, entries l i j⟩
  let B (l : ι) : Matrix m n (R ⧸ I) := .of fun i j => Ideal.Quotient.mkₐ F I ⟨A l i j, entries l i j⟩
  have overK (x : ι → F) : (M x).map R.val.toRingHom = ∑ l, x l • A l := by ext; simp [M, Matrix.sum_apply]
  have overL (x : ι → F) : (M x).map (Ideal.Quotient.mkₐ F I).toRingHom = ∑ l, x l • B l := by
    ext
    simp only [M, B, Matrix.sum_apply, map_apply, of_apply, Matrix.smul_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sum, map_smul]
  refine ⟨R ⧸ I, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing F _, B, ?_, fun x => ?_⟩
  · have value : (((M f).submatrix r c).det : K) = ((∑ l, f l • A l).submatrix r c).det :=
      (R.val.map_det _).trans (congrArg (fun N => (N.submatrix r c).det) (overK f))
    have unit : IsUnit ((M f).submatrix r c).det :=
      isUnit_iff_exists_inv.2 ⟨⟨_, inverse⟩, Subtype.ext (by rw [R.coe_mul, value]; exact mul_inv_cancel₀ minor)⟩
    rw [← overL]
    exact le_rank_iff_exists_minor.2 ⟨r, c, ((Ideal.Quotient.mk I).map_det _).symm.trans_ne (unit.map _).ne_zero⟩
  · rw [← overK, ← overL]
    exact rank_map_le_rank_map _ Subtype.val_injective _

open MvPolynomial in
/-- The largest rank in a span over `K` is attained with coefficients in the infinite subfield `F`, since a minor is a
polynomial in the coefficients. -/
private theorem exists_coefficients_in_subfield [Infinite F] (A : ι → Matrix m n K) (y : ι → K) :
    ∃ x : ι → F, (∑ l, y l • A l).rank ≤ (∑ l, x l • A l).rank := by
  obtain ⟨r, c, minor⟩ := le_rank_iff_exists_minor.1 (le_refl (∑ l, y l • A l).rank)
  let generic : MvPolynomial ι K := det (.of fun i j => ∑ l, X l * C (A l (r i) (c j)))
  have value (z : ι → K) : eval z generic = ((∑ l, z l • A l).submatrix r c).det :=
    (RingHom.map_det _ _).trans (congrArg det (by ext; simp [Matrix.sum_apply]))
  contrapose! minor with low
  suffices generic = 0 by rw [← value, this, map_zero]
  refine funext_set _ (fun _ => Set.infinite_range_of_injective (algebraMap F K).injective) fun z hz => ?_
  choose x hx using Set.mem_univ_pi.1 hz
  simp only [value, map_zero, ← hx, algebraMap_smul]
  exact by_contra fun ne => (low x).not_ge (le_rank_iff_exists_minor.2 ⟨r, c, ne⟩)

private theorem RankRatioLE.rank_combination_le [Infinite F] {X : Set (ι → F)} {v γ : ℝ} (ratio : RankRatioLE F X .univ v)
    (hv : 0 ≤ v) (A : ι → Matrix m n K) (low : ∀ x ∈ X, (∑ l, algebraMap F K (x l) • A l).rank ≤ γ) (y : ι → K) :
    (∑ l, y l • A l).rank ≤ v * γ := by
  simp only [algebraMap_smul] at low
  obtain ⟨f, hf⟩ := exists_coefficients_in_subfield (F := F) A y
  obtain ⟨L, _, _, _, B, keeps, lowers⟩ := exists_specialization A f
  obtain ⟨x, hx, le⟩ := ratio.finite_extension (Fintype.linearCombination F B) f
  calc ((∑ l, y l • A l).rank : ℝ) ≤ (∑ l, f l • B l).rank := Nat.cast_le.2 (hf.trans keeps)
    _ ≤ v * (∑ l, x l • B l).rank := le
    _ ≤ v * γ := mul_le_mul_of_nonneg_left ((Nat.cast_le.2 (lowers x)).trans (low x hx)) hv

end Algebra

/-- **Lemma 5.3.** Let `φ` embed `F` in a field `K`. If the combinations of the `K`-linear maps `A l` with coefficients from
`X` have rank at most `γ`, then all their combinations over `K` have rank at most `vγ`. -/
theorem RankRatioLE.extension [Infinite F] {U U' : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup U'] [Module K U'] [FiniteDimensional K U'] {X : Set (ι → F)} {v γ : ℝ} (ratio : RankRatioLE F X .univ v)
    (hv : 0 ≤ v) (φ : F →+* K) (A : ι → U →ₗ[K] U') (low : ∀ x ∈ X, linearRank (∑ l, φ (x l) • A l) ≤ γ) (y : ι → K) :
    linearRank (∑ l, y l • A l) ≤ v * γ := by
  let _ := φ.toAlgebra
  simp only [← rank_asMatrix, map_sum, LinearEquiv.map_smul] at low ⊢
  exact ratio.rank_combination_le hv _ low y

end RankBarrier
