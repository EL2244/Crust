import Shared.LinearAlgebra.Definitions.Matrices

/-! # Dimensions of subspaces

Dimensions of sums, intersections, images and preimages; bases and subspaces of a given dimension; and
orthogonal complements for the dot product, over any field. -/

open Module Submodule

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

namespace Submodule

theorem finrank_map_of_injective {f : V →ₗ[K] W} (hf : Function.Injective f) (S : Submodule K V) :
    finrank K (S.map f) = finrank K S := (equivMapOfInjective f hf S).finrank_eq.symm

/-- Rank and nullity, for a linear map restricted to a subspace. -/
theorem finrank_map_add_finrank_inf_ker (f : V →ₗ[K] W) (S : Submodule K V) [FiniteDimensional K S] :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K V) = finrank K S := by
  rw [← (f.domRestrict S).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, ← map_comap_subtype,
    finrank_map_subtype_eq]
  rfl

theorem finrank_sup_of_disjoint {S T : Submodule K V} [FiniteDimensional K S] [FiniteDimensional K T]
    (h : Disjoint S T) : finrank K (S ⊔ T : Submodule K V) = finrank K S + finrank K T := by
  rw [← finrank_sup_add_finrank_inf_eq, h.eq_bot, finrank_bot, add_zero]

/-- A subspace of dimension `d` is the span of `d` independent vectors. -/
theorem exists_linearIndependent_span_eq (S : Submodule K V) [FiniteDimensional K S] {d : ℕ}
    (hd : finrank K S = d) : ∃ b : Fin d → V, LinearIndependent K b ∧ span K (Set.range b) = S := by
  let b := finBasisOfFinrankEq K S hd
  refine ⟨S.subtype ∘ b, b.linearIndependent.map' _ S.ker_subtype, ?_⟩
  rw [Set.range_comp, ← map_span, b.span_eq, map_subtype_top]

section FiniteDimensional

variable [FiniteDimensional K V]

/-- Codimension is subadditive. -/
theorem finrank_add_finrank_le_finrank_inf_add (S T : Submodule K V) :
    finrank K S + finrank K T ≤ finrank K (S ⊓ T : Submodule K V) + finrank K V := by
  have := finrank_sup_add_finrank_inf_eq S T
  have := (S ⊔ T).finrank_le
  omega

/-- Two subspaces whose dimensions add up to more than that of the space share a nonzero vector. -/
theorem exists_mem_ne_zero_of_finrank_lt_add {S T : Submodule K V} (h : finrank K V < finrank K S + finrank K T) :
    ∃ v ∈ S, v ∈ T ∧ v ≠ 0 := by
  obtain ⟨v, hv, h0⟩ := exists_mem_ne_zero_of_ne_bot (p := S ⊓ T) fun e =>
    h.not_ge (finrank_add_finrank_le_of_disjoint (disjoint_iff.2 e))
  exact ⟨v, hv.1, hv.2, h0⟩

theorem finrank_finset_sup_le {ι : Type*} (s : Finset ι) (S : ι → Submodule K V) :
    finrank K (s.sup S : Submodule K V) ≤ ∑ i ∈ s, finrank K (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, finrank_bot]; exact Nat.zero_le _
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_iSup_le {ι : Type*} [Fintype ι] (S : ι → Submodule K V) :
    finrank K (⨆ i, S i : Submodule K V) ≤ ∑ i, finrank K (S i) :=
  (finrank_mono (iSup_le fun i => Finset.le_sup (Finset.mem_univ i))).trans (finrank_finset_sup_le _ S)

/-- The dimension of a preimage. -/
theorem finrank_comap (f : V →ₗ[K] W) (T : Submodule K W) :
    finrank K (T.comap f) = finrank K (LinearMap.range f ⊓ T : Submodule K W) + finrank K (LinearMap.ker f) := by
  rw [← finrank_map_add_finrank_inf_ker f (T.comap f), map_comap_eq,
    inf_eq_right.2 (LinearMap.ker_le_comap f : _ ≤ T.comap f)]

/-- Between two nested subspaces there are subspaces of every intermediate dimension. -/
theorem exists_between_finrank_eq {S T : Submodule K V} (h : S ≤ T) {d : ℕ} (hS : finrank K S ≤ d)
    (hT : d ≤ finrank K T) : ∃ U : Submodule K V, S ≤ U ∧ U ≤ T ∧ finrank K U = d := by
  induction d, hS using Nat.le_induction with
  | base => exact ⟨S, le_rfl, h, rfl⟩
  | succ d _ ih =>
    obtain ⟨U, hSU, hUT, rfl⟩ := ih (by omega)
    obtain ⟨v, hv, hvU⟩ := Set.not_subset.1 fun e : T ≤ U => absurd (finrank_mono e) (by omega)
    exact ⟨U ⊔ span K {v}, hSU.trans le_sup_left, sup_le hUT ((span_singleton_le_iff_mem _ _).2 hv),
      finrank_sup_span_singleton hvU⟩

theorem exists_le_finrank_eq (T : Submodule K V) {d : ℕ} (h : d ≤ finrank K T) :
    ∃ U : Submodule K V, U ≤ T ∧ finrank K U = d :=
  (exists_between_finrank_eq bot_le ((finrank_bot K V).trans_le d.zero_le) h).imp fun _ => And.right

theorem exists_ge_finrank_eq (S : Submodule K V) {d : ℕ} (h : finrank K S ≤ d) (hd : d ≤ finrank K V) :
    ∃ U : Submodule K V, S ≤ U ∧ finrank K U = d :=
  (exists_between_finrank_eq le_top h (hd.trans (finrank_top K V).ge)).imp fun _ hU => ⟨hU.1, hU.2.2⟩

end FiniteDimensional

/-- A subspace has a complement inside every larger subspace. -/
theorem exists_disjoint_sup_eq {S T : Submodule K V} (h : S ≤ T) : ∃ U ≤ T, Disjoint S U ∧ S ⊔ U = T := by
  obtain ⟨U, hd, rfl⟩ := IsModularLattice.exists_disjoint_and_sup_eq h
  exact ⟨U, le_sup_right, hd, rfl⟩

/-- A vector outside a subspace is told apart from it by a linear form. -/
theorem exists_dual_eq_one_of_notMem {S : Submodule K V} {v : V} (h : v ∉ S) :
    ∃ f : Dual K V, f v = 1 ∧ ∀ s ∈ S, f s = 0 := by
  obtain ⟨f, h0, h1⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[K] K) h 1
  exact ⟨f, h1, fun s hs => LinearMap.congr_fun h0 ⟨s, hs⟩⟩

end Submodule

/-! ## Independent families -/

/-- An independent part of a finite family extends, within the family, to a basis of its span. -/
theorem exists_finset_extension_span_eq {ι : Type*} [Finite ι] (v : ι → V) {s : Finset ι}
    (hs : LinearIndependent K fun i : s => v i) :
    ∃ t : Finset ι, s ⊆ t ∧ (LinearIndependent K fun i : t => v i) ∧
      span K (Set.range fun i : t => v i) = span K (Set.range v) ∧ t.card = finrank K (span K (Set.range v)) := by
  obtain ⟨t, -, hst, hspan, ht⟩ := exists_linearIndepOn_extension (K := K) (v := v) (s := s) hs (Set.subset_univ _)
  obtain ⟨t, rfl⟩ : ∃ u : Finset ι, (u : Set ι) = t := ⟨_, (Set.toFinite t).coe_toFinset⟩
  have e : span K (Set.range fun i : t => v i) = span K (Set.range v) := by
    refine le_antisymm (span_mono (Set.range_comp_subset_range _ v)) (span_le.2 ?_)
    rwa [Set.image_univ, Set.image_eq_range] at hspan
  exact ⟨t, hst, ht, e, by rw [← e, finrank_span_eq_card (b := fun i : t => v i) ht, Fintype.card_coe]⟩

/-- A finite family whose span has dimension at least `d` has `d` independent members. -/
theorem exists_linearIndependent_comp_of_le_finrank {ι : Type*} [Finite ι] (v : ι → V) {d : ℕ}
    (h : d ≤ finrank K (span K (Set.range v))) : ∃ f : Fin d ↪ ι, LinearIndependent K (v ∘ f) := by
  obtain ⟨t, -, ht, -, hc⟩ := exists_finset_extension_span_eq (K := K) v (s := ∅) linearIndependent_empty_type
  obtain ⟨f⟩ : Nonempty (Fin d ↪ t) := Function.Embedding.nonempty_of_card_le (by simpa [hc] using h)
  exact ⟨f.trans (Function.Embedding.subtype _), ht.comp f f.injective⟩

/-- Fewer linear equations than dimensions have a nonzero solution. -/
theorem LinearMap.exists_mem_ne_zero_map_eq_zero [FiniteDimensional K W] (f : V →ₗ[K] W) {S : Submodule K V}
    (h : finrank K W < finrank K S) : ∃ v ∈ S, v ≠ 0 ∧ f v = 0 := by
  have := FiniteDimensional.of_finrank_pos (Nat.zero_lt_of_lt h)
  obtain ⟨v, hv, h0⟩ := exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f.domRestrict S) h)
  exact ⟨v, v.2, fun e => h0 (Subtype.ext e), hv⟩

/-- Fewer homogeneous linear equations than unknowns have a nonzero solution. -/
theorem Matrix.exists_ne_zero_mulVec_eq_zero_of_card_lt {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    (h : Fintype.card m < Fintype.card n) : ∃ v, v ≠ 0 ∧ A.mulVec v = 0 :=
  (A.mulVecLin.exists_mem_ne_zero_map_eq_zero (S := ⊤) (by
    rwa [finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card])).imp fun _ => And.right

/-! ## Orthogonal complements -/

/-- Every linear form on `Kⁿ` is the dot product with a vector. -/
theorem Module.Dual.exists_eq_dotProduct {n : Type*} [Fintype n] (f : Dual K (n → K)) : ∃ w, ∀ v, f v = v ⬝ᵥ w := by
  classical
  obtain ⟨w, rfl⟩ := (dotProductEquiv K n).surjective f
  exact ⟨w, fun v => dotProduct_comm w v⟩

namespace Submodule

variable {m n : Type*} [Fintype n] {S T : Submodule K (n → K)}

theorem mem_perp {w : n → K} : w ∈ S.perp ↔ ∀ v ∈ S, v ⬝ᵥ w = 0 := Iff.rfl

theorem mem_perp' {w : n → K} : w ∈ S.perp ↔ ∀ v ∈ S, w ⬝ᵥ v = 0 := by simp only [mem_perp, dotProduct_comm w]

theorem le_perp_comm : S ≤ T.perp ↔ T ≤ S.perp :=
  ⟨fun h _ hw _ hv => mem_perp'.1 (h hv) _ hw, fun h _ hw _ hv => mem_perp'.1 (h hv) _ hw⟩

theorem perp_anti (h : S ≤ T) : T.perp ≤ S.perp := fun _ hw v hv => hw v (h hv)

theorem mem_perp_span {s : Set (n → K)} {w : n → K} : w ∈ (span K s).perp ↔ ∀ v ∈ s, v ⬝ᵥ w = 0 :=
  span_le (p := LinearMap.ker ((dotProductBilin K K).flip w))

/-- A vector outside a subspace violates one of the subspace's linear constraints. -/
theorem exists_mem_perp_dotProduct_eq_one {v : n → K} (h : v ∉ S) : ∃ w ∈ S.perp, v ⬝ᵥ w = 1 := by
  obtain ⟨f, h1, h0⟩ := exists_dual_eq_one_of_notMem h
  obtain ⟨w, hw⟩ := f.exists_eq_dotProduct
  exact ⟨w, fun s hs => (hw s).symm.trans (h0 s hs), hw v ▸ h1⟩

@[simp] theorem perp_perp (S : Submodule K (n → K)) : S.perp.perp = S := by
  refine le_antisymm (fun v hv => by_contra fun h => ?_) (le_perp_comm.1 le_rfl)
  obtain ⟨w, hw, h1⟩ := exists_mem_perp_dotProduct_eq_one h
  exact one_ne_zero (h1.symm.trans (mem_perp'.1 hv w hw))

@[simp] theorem perp_le_perp_iff : T.perp ≤ S.perp ↔ S ≤ T := by rw [le_perp_comm, perp_perp]

@[simp] theorem perp_inj : S.perp = T.perp ↔ S = T := ⟨fun h => by rw [← S.perp_perp, h, perp_perp], congrArg _⟩

@[simp] theorem perp_bot : (⊥ : Submodule K (n → K)).perp = ⊤ := top_unique (le_perp_comm.1 bot_le)

@[simp] theorem perp_top : (⊤ : Submodule K (n → K)).perp = ⊥ := by rw [← perp_bot, perp_perp]

theorem perp_sup (S T : Submodule K (n → K)) : (S ⊔ T).perp = S.perp ⊓ T.perp :=
  eq_of_forall_le_iff fun U => by rw [le_inf_iff, le_perp_comm, sup_le_iff, le_perp_comm, le_perp_comm (S := T)]

theorem perp_inf (S T : Submodule K (n → K)) : (S ⊓ T).perp = S.perp ⊔ T.perp := by
  rw [← perp_inj, perp_sup, perp_perp, perp_perp, perp_perp]

theorem perp_iSup {ι : Sort*} (S : ι → Submodule K (n → K)) : (⨆ i, S i).perp = ⨅ i, (S i).perp :=
  eq_of_forall_le_iff fun U => by
    rw [le_iInf_iff, le_perp_comm, iSup_le_iff]
    exact forall_congr' fun _ => le_perp_comm

/-- The kernel of a matrix is the complement of its row space. -/
theorem perp_span_rows (A : Matrix m n K) : (span K (Set.range A.row)).perp = LinearMap.ker A.mulVecLin := by
  ext w
  rw [mem_perp_span, Set.forall_mem_range, LinearMap.mem_ker, funext_iff]
  rfl

/-- The complement of the column space of a matrix is the kernel of its transpose. -/
theorem perp_range_mulVecLin [Fintype m] (A : Matrix m n K) :
    (LinearMap.range A.mulVecLin).perp = LinearMap.ker A.transpose.mulVecLin := by
  rw [Matrix.range_mulVecLin, ← perp_span_rows]
  rfl

/-- `dim S + dim S^⊥ = n`. -/
theorem finrank_add_finrank_perp (S : Submodule K (n → K)) : finrank K S + finrank K S.perp = Fintype.card n := by
  obtain ⟨b, hb, hS⟩ := S.exists_linearIndependent_span_eq rfl
  -- The matrix whose rows are a basis of `S` is onto, and its kernel is `S^⊥`.
  have onto : LinearMap.range (Matrix.of b).mulVecLin = ⊤ := by
    rw [← perp_inj, perp_range_mulVecLin, perp_top, LinearMap.ker_eq_bot']
    intro c hc
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum] at hc
    exact funext (Fintype.linearIndependent_iff.1 hb c hc)
  have hker : LinearMap.ker (Matrix.of b).mulVecLin = S.perp := (perp_span_rows _).symm.trans (congrArg _ hS)
  have h := (Matrix.of b).mulVecLin.finrank_range_add_finrank_ker
  rwa [onto, hker, finrank_top, finrank_fin_fun, finrank_fintype_fun_eq_card] at h

theorem finrank_perp (S : Submodule K (n → K)) : finrank K S.perp = Fintype.card n - finrank K S := by
  have := S.finrank_add_finrank_perp
  omega

theorem finrank_le_card (S : Submodule K (n → K)) : finrank K S ≤ Fintype.card n :=
  Nat.le.intro S.finrank_add_finrank_perp

/-- The dimensions of two orthogonal subspaces add up to at most `n`. -/
theorem finrank_add_finrank_le_of_le_perp (h : T ≤ S.perp) : finrank K S + finrank K T ≤ Fintype.card n :=
  S.finrank_add_finrank_perp ▸ Nat.add_le_add_left (finrank_mono h) _

end Submodule

/-- **The Fredholm alternative**: `A x = b` is solvable unless some combination of the equations reads `0 = c` with
`c ≠ 0`. -/
theorem Matrix.exists_mulVec_eq_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K) (b : m → K) :
    (∃ x, A.mulVec x = b) ↔ ∀ y, A.vecMul y = 0 → y ⬝ᵥ b = 0 := by
  change b ∈ LinearMap.range A.mulVecLin ↔ _
  rw [← perp_perp (LinearMap.range _), perp_range_mulVecLin, mem_perp]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
