import MatchingSDP.Definitions

/-!
# First properties of formulations and psd rank

A projection or a slice of a set needs no larger a formulation than the set, and a submatrix has no larger psd rank than
the matrix.
-/

namespace MatchingSDP

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {K : Set E} {r : ℕ} {s t : ℝ}

/-- The solutions of the linear equations `f x = c`. -/
def levelSet (f : E →ₗ[ℝ] F) (c : F) : AffineSubspace ℝ E := (affineSpan ℝ {c}).comap f.toAffineMap

@[simp] theorem mem_levelSet {f : E →ₗ[ℝ] F} {c : F} {x : E} : x ∈ levelSet f c ↔ f x = c := by simp [levelSet]

theorem HasFormulation.image (h : HasFormulation K r) (f : E →ₗ[ℝ] F) : HasFormulation (f '' K) r := by
  obtain ⟨S, ψ, hS, rfl⟩ := h
  exact ⟨S, f.toAffineMap.comp ψ, hS, Set.image_image ..⟩

theorem HasFormulation.slice (h : HasFormulation K r) (f : E →ₗ[ℝ] F) (c : F) :
    HasFormulation (K ∩ {x | f x = c}) r := by
  obtain ⟨_, ψ, ⟨L, rfl⟩, rfl⟩ := h
  refine ⟨_, ψ, ⟨L ⊓ (levelSet f c).comap ψ, rfl⟩, ?_⟩
  rw [← Set.image_inter_preimage]
  exact congrArg _ (Set.ext fun _ => by simp [AffineSubspace.mem_inf_iff, and_right_comm])

theorem NeedsSize.mono (h : NeedsSize K s) (le : t ≤ s) : NeedsSize K t := fun r hr => le.trans (h r hr)

end

section
variable {ι κ ι' κ' : Type*} {S : Matrix ι κ ℝ} {S' : Matrix ι' κ' ℝ} {r : ℕ} {s t : ℝ}

theorem PsdRankAtLeast.mono (h : PsdRankAtLeast S s) (le : t ≤ s) : PsdRankAtLeast S t :=
  fun r hr => le.trans (h r hr)

/-- A lower bound for a submatrix is one for the matrix. Rows and columns may repeat. -/
theorem PsdRankAtLeast.of_submatrix (h : PsdRankAtLeast S' s) (row : ι' → ι) (col : κ' → κ)
    (entry : ∀ i j, S' i j = S (row i) (col j)) : PsdRankAtLeast S s := fun r ⟨A, B, hA, hB, hS⟩ =>
  h r ⟨A ∘ row, B ∘ col, fun _ => hA _, fun _ => hB _, fun i j => (entry i j).trans (hS _ _)⟩

theorem PsdRankAtLeast.transpose (h : PsdRankAtLeast S s) : PsdRankAtLeast S.transpose s := fun r ⟨A, B, hA, hB, hS⟩ =>
  h r ⟨B, A, hB, hA, fun i j => (hS j i).trans (Matrix.trace_mul_comm ..)⟩

end

section
variable {ι : Type} {family : Set (Set ι)}

theorem incidence_apply (S : Set ι) (i : ι) [Decidable (i ∈ S)] : incidence S i = if i ∈ S then 1 else 0 :=
  S.indicator_apply 1 i

theorem incidence_nonneg (S : Set ι) (i : ι) : 0 ≤ incidence S i := Set.indicator_apply_nonneg fun _ => zero_le_one

theorem incidence_le_one (S : Set ι) (i : ι) : incidence S i ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) i

theorem incidence_mem_polytope {S : Set ι} (h : S ∈ family) : incidence S ∈ polytope family :=
  subset_convexHull ℝ _ ⟨S, h, rfl⟩

/-- A convex set that contains the vertices contains the polytope. -/
theorem polytope_subset {K : Set (ι → ℝ)} (convex : Convex ℝ K) (h : ∀ S ∈ family, incidence S ∈ K) :
    polytope family ⊆ K :=
  convexHull_min (Set.image_subset_iff.2 h) convex

/-- `x(T)`, the sum of the coordinates of `x` in `T`. -/
def total (T : Finset ι) : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ T, .proj i

@[simp] theorem total_apply (T : Finset ι) (x : ι → ℝ) : total T x = ∑ i ∈ T, x i := by simp [total]

open Classical Finset in
theorem sum_incidence (T : Finset ι) (S : Set ι) : ∑ i ∈ T, incidence S i = #{i ∈ T | i ∈ S} := by
  simp [incidence_apply]

end

end MatchingSDP
