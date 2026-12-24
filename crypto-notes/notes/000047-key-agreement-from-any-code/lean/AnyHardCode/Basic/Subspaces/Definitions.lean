import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Probability.Basic

/-! # Subspaces as data

A subspace of `ι → F` is written as its reduced echelon form, padded with zero rows to a square matrix. -/

noncomputable section
namespace Submodule
open Complexity Matrix

variable {F ι κ : Type} [Field F]

/-! ## A uniform vector of a subspace -/

section
variable {M : Type} [AddCommGroup M] [Module F M] [Finite M] {V : Submodule F M} {v : M}

/-- The uniform law on a subspace. -/
protected def unif (V : Submodule F M) : Law M := law fun v : V => (v : M)

@[simp] theorem mem_support_unif : v ∈ V.unif.support ↔ v ∈ V := by simp [Submodule.unif]

end

/-! ## The echelon form -/

variable [Coded ι]

/-- The rows of the reduced echelon form. -/
def rows [Finite ι] (V : Submodule F (ι → F)) : ι → ι → F := @echelon ι F (Fintype.ofFinite ι) (codeOrder ι) _ V

theorem rows_eq [Fintype ι] (V : Submodule F (ι → F)) : V.rows = @echelon ι F _ (codeOrder ι) _ V :=
  congrArg (fun inst => @echelon ι F inst (codeOrder ι) _ V) (Subsingleton.elim _ _)

@[simp] theorem span_rows [Finite ι] (V : Submodule F (ι → F)) : span F (Set.range V.rows) = V :=
  @span_echelon ι F (Fintype.ofFinite ι) (codeOrder ι) _ V

theorem rows_mem [Finite ι] (V : Submodule F (ι → F)) (i : ι) : V.rows i ∈ V := V.span_rows.le (subset_span ⟨i, rfl⟩)

theorem rows_injective [Finite ι] : Function.Injective (rows : Submodule F (ι → F) → _) := fun V W h => by
  rw [← V.span_rows, h, span_rows]

/-- The entries are listed row by row, without their indices. -/
instance [Finite ι] [Coded F] : Coded (Submodule F (ι → F)) :=
  .comap (fun V => (allOf ι).map fun i => (allOf ι).map (V.rows i)) fun _ _ h => rows_injective <| funext₂ fun i j =>
    List.map_inj_left.1 (List.map_inj_left.1 h i (mem_allOf i)) j (mem_allOf j)

/-- A subspace takes about `|ι|²` field elements to write down. -/
theorem size_enc_le [Finite ι] [Coded F] {k : ℕ} (h : ∀ c : F, (enc c).size ≤ k) (V : Submodule F (ι → F)) :
    (enc V).size ≤ Nat.card ι * (Nat.card ι * (k + 1) + 2) + 1 := by
  refine (size_enc_list_le (l := (allOf ι).map fun i => (allOf ι).map (V.rows i)) (k := Nat.card ι * (k + 1) + 1)
    fun row mem => ?_).trans (by simp)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem
  exact (size_enc_list_le fun c _ => h c).trans (by simp)

variable [Fintype ι] (V : Submodule F (ι → F)) {v : ι → F}

/-- A projection onto `V`. -/
def project : (ι → F) →ₗ[F] ι → F := (Matrix.of V.rows).vecMulLinear

theorem project_apply (v : ι → F) (j : ι) : V.project v j = ∑ i, v i * V.rows i j := rfl

theorem project_eq_sum (v : ι → F) : V.project v = ∑ i, v i • V.rows i := vecMul_eq_sum ..

theorem project_mem (v : ι → F) : V.project v ∈ V :=
  V.project_eq_sum v ▸ V.sum_mem fun i _ => V.smul_mem _ (V.rows_mem i)

theorem project_of_mem {V : Submodule F (ι → F)} (h : v ∈ V) : V.project v = v := by
  rw [project_eq_sum, rows_eq]
  exact @sum_smul_echelon ι F _ (codeOrder ι) _ V v h

theorem mem_iff_project : v ∈ V ↔ V.project v = v := ⟨project_of_mem, fun h => h ▸ V.project_mem v⟩

/-! ## Linear equations on a subspace -/

variable [Fintype κ] [Coded κ] (f : (ι → F) →ₗ[F] κ → F) (b : κ → F)

open Classical in
/-- A vector `v` of `V` with `f v = b`, if there is one. -/
def solve : ι → F := V.project (genInverse (LinearMap.toMatrix' (f ∘ₗ V.project)) *ᵥ b)

theorem solve_mem : V.solve f b ∈ V := V.project_mem _

theorem apply_solve (h : ∃ v ∈ V, f v = b) : f (V.solve f b) = b := by
  classical
  obtain ⟨v, mem, eq⟩ := h
  refine (LinearMap.toMatrix'_mulVec (f ∘ₗ V.project) _).symm.trans (mulVec_genInverse _ ⟨v, ?_⟩)
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, project_of_mem mem, eq]

end Submodule
