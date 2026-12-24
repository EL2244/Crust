import Foundations.Math.F2

/-! Linear algebra: right inverses of linear maps, factorisation of linear maps, and cardinalities and
dimensions of subspaces over `F2`. -/

noncomputable section

namespace Pke

open Module

section Field
variable {k M M' M'' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  [AddCommGroup M''] [Module k M'']

/-- For every linear map between vector spaces there is a linear map that is a right inverse on the range. -/
theorem exists_apply_eq_of_mem_range (T : M →ₗ[k] M') : ∃ g : M' →ₗ[k] M, ∀ y ∈ LinearMap.range T, T (g y) = y := by
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, fun y hy => ?_⟩
  have hgy : g y = s ⟨y, hy⟩ := LinearMap.congr_fun hg ⟨y, hy⟩
  rw [hgy]
  exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨y, hy⟩)

/-- If the kernel of `A` is contained in the kernel of `B`, then `B` factors linearly through `A`. -/
theorem exists_factor (A : M →ₗ[k] M') (B : M →ₗ[k] M'') (h : LinearMap.ker A ≤ LinearMap.ker B) :
    ∃ Q : M' →ₗ[k] M'', ∀ u, B u = Q (A u) :=
  let ⟨g, hg⟩ := exists_apply_eq_of_mem_range A
  ⟨B ∘ₗ g, fun u => LinearMap.sub_mem_ker_iff.1 (h (LinearMap.sub_mem_ker_iff.2 (hg _ ⟨u, rfl⟩).symm))⟩

theorem finrank_map₂_le [Module.Finite k M] [Module.Finite k M'] (f : M →ₗ[k] M' →ₗ[k] M'') (p : Submodule k M)
    (q : Submodule k M') : finrank k (Submodule.map₂ f p q) ≤ finrank k p * finrank k q := by
  rw [TensorProduct.map₂_eq_range_lift_comp_mapIncl, ← finrank_tensorProduct]
  exact LinearMap.finrank_range_le _

end Field

variable {U W : Type} [AddCommGroup U] [Module F2 U] [Finite U] [AddCommGroup W] [Module F2 W]

theorem card_submodule (R : Submodule F2 U) : Nat.card R = 2 ^ finrank F2 R := by
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod]

/-- The finite set of elements of a subspace. -/
noncomputable def members (R : Submodule F2 U) : Finset U := (R : Set U).toFinite.toFinset

@[simp] theorem mem_members {R : Submodule F2 U} {y : U} : y ∈ members R ↔ y ∈ R := by simp [members]

theorem card_members (R : Submodule F2 U) : (members R).card = 2 ^ finrank F2 R := by
  rw [members, ← Nat.card_eq_card_finite_toFinset]
  exact card_submodule R

instance [Finite W] : Finite (U →ₗ[F2] W) := Finite.of_injective _ DFunLike.coe_injective

/-- Rank-nullity for the restriction of a linear map to a subspace. -/
theorem finrank_inf_ker_add_finrank_map (R : Submodule F2 U) (A : U →ₗ[F2] W) :
    finrank F2 (R ⊓ LinearMap.ker A : Submodule F2 U) + finrank F2 (R.map A) = finrank F2 R := by
  rw [← (A.domRestrict R).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, add_comm]

/-- A family of at most `2 ^ a` subspaces, each of codimension greater than `a`, misses some vector. -/
theorem exists_forall_notMem {ι : Type} [Fintype ι] {a : ℕ} (A : ι → Submodule F2 U) (hι : Fintype.card ι ≤ 2 ^ a)
    (hA : ∀ i, finrank F2 (A i) + (a + 1) ≤ finrank F2 U) : ∃ u, ∀ i, u ∉ A i := by
  classical
  by_contra! hcover
  have hU : Nat.card U = 2 ^ finrank F2 U := by rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod]
  have hle : Nat.card U ≤ ∑ i, Nat.card (A i) := by
    rw [← Nat.card_sigma]
    refine Nat.card_le_card_of_surjective (fun p : Σ i, A i => (p.2 : U)) fun u => ?_
    obtain ⟨i, hi⟩ := hcover u
    exact ⟨⟨i, u, hi⟩, rfl⟩
  have : Nat.card U * 2 ^ (a + 1) ≤ 2 ^ a * Nat.card U :=
    calc Nat.card U * 2 ^ (a + 1) ≤ ∑ i, Nat.card (A i) * 2 ^ (a + 1) := by
          rw [← Finset.sum_mul]
          exact Nat.mul_le_mul_right _ hle
      _ ≤ ∑ _ : ι, Nat.card U := Finset.sum_le_sum fun i _ => by
          rw [card_submodule, hU, ← pow_add]
          exact Nat.pow_le_pow_right two_pos (hA i)
      _ ≤ 2 ^ a * Nat.card U := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hι
  rw [mul_comm] at this
  have := Nat.le_of_mul_le_mul_right this Nat.card_pos
  have := Nat.two_pow_pos a
  omega

/-- Given at most `2 ^ a` subspaces of dimension greater than `a`, there is a linear form that is not
identically zero on any of them. -/
theorem exists_form {ι : Type} [Fintype ι] {a : ℕ} (K : ι → Submodule F2 U) (hι : Fintype.card ι ≤ 2 ^ a)
    (hK : ∀ i, a + 1 ≤ finrank F2 (K i)) : ∃ φ : U →ₗ[F2] F2, ∀ i, ∃ u ∈ K i, φ u = 1 := by
  have := Fintype.ofFinite (Dual F2 U)
  obtain ⟨φ, hφ⟩ := exists_forall_notMem (fun i => (K i).dualAnnihilator) hι fun i => by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq (K i)
    have := hK i
    rw [Subspace.dual_finrank_eq]
    omega
  refine ⟨φ, fun i => ?_⟩
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ K i, φ u ≠ 0 := by simpa [Submodule.mem_dualAnnihilator] using hφ i
  exact ⟨u, hu, F2.eq_one_of_ne_zero hne⟩

end Pke
