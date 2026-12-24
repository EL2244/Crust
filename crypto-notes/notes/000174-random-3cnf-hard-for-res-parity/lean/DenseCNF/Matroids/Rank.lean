import DenseCNF.Spaces
/-!
# The rank of a set of forms

Rado's theorem is applied to multiples of the rank, so we work with polymatroids, which are more general than Mathlib's
`Matroid`.
-/
noncomputable section
namespace DenseCNF
open Finset
variable {E E' α β : Type} [AddCommGroup E] [Module 𝔽₂ E] [AddCommGroup E'] [Module 𝔽₂ E']
  {v : α → E} {A B : Finset α} {X Y : Space E}

/-- The space spanned by the forms `v e` with `e ∈ A`. -/
def spanOf (v : α → E) (A : Finset α) : Space E := Submodule.span 𝔽₂ (v '' A)

theorem spanOf_le : spanOf v A ≤ X ↔ ∀ e ∈ A, v e ∈ X := by simp [spanOf, Submodule.span_le, Set.subset_def]

theorem mem_spanOf (v : α → E) {e : α} (h : e ∈ A) : v e ∈ spanOf v A := spanOf_le.1 le_rfl e h

@[gcongr] theorem spanOf_mono (h : A ⊆ B) : spanOf v A ≤ spanOf v B := spanOf_le.2 fun _ he => mem_spanOf v (h he)

@[simp] theorem spanOf_empty : spanOf v ∅ = ⊥ := by simp [spanOf]

theorem spanOf_union [DecidableEq α] : spanOf v (A ∪ B) = spanOf v A ⊔ spanOf v B :=
  eq_of_forall_ge_iff fun _ => by simp [spanOf_le, or_imp, forall_and]

theorem spanOf_image [DecidableEq α] (t : β → α) (S : Finset β) : spanOf v (S.image t) = spanOf (v ∘ t) S :=
  eq_of_forall_ge_iff fun _ => by simp [spanOf_le]

theorem map_spanOf (π : E →ₗ[𝔽₂] E') : (spanOf v A).map π = spanOf (π ∘ v) A :=
  eq_of_forall_ge_iff fun _ => by simp [Submodule.map_le_iff_le_comap, spanOf_le]

theorem spanOf_congr {v' : α → E} (h : ∀ e ∈ A, v e = v' e) : spanOf v A = spanOf v' A :=
  congrArg _ (Set.image_congr h)

theorem dim_spanOf_le (v : α → E) (A : Finset α) : dim (spanOf v A) ≤ #A := by
  classical
  simpa [spanOf] using (dim_span_le (A.image v)).trans card_image_le

/-- The rank function of a polymatroid. -/
structure IsRank [DecidableEq α] (r : Finset α → ℕ) : Prop where
  empty : r ∅ = 0
  mono : Monotone r
  submodular : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

theorem IsRank.const_mul [DecidableEq α] {r : Finset α → ℕ} (hr : IsRank r) (q : ℕ) : IsRank fun A => q * r A where
  empty := by simp [hr.empty]
  mono _ _ h := Nat.mul_le_mul_left q (hr.mono h)
  submodular A B := by simpa only [mul_add] using Nat.mul_le_mul_left q (hr.submodular A B)

variable [Finite E]

theorem isRank_dimOver [DecidableEq α] (v : α → E) (X : Space E) : IsRank fun A => dimOver (spanOf v A) X where
  empty := by simp [dimOver]
  mono _ _ h := dimOver_mono (spanOf_mono h) le_rfl
  submodular A B := by
    have modular := dim_sup_add_dim_inf (X ⊔ spanOf v A) (X ⊔ spanOf v B)
    rw [← sup_sup_distrib_left, ← spanOf_union] at modular
    have : dim (X ⊔ spanOf v (A ∩ B)) ≤ dim ((X ⊔ spanOf v A) ⊓ (X ⊔ spanOf v B)) :=
      dim_mono (le_inf (by gcongr; simp) (by gcongr; simp))
    simp only [← dimOver_add_dim] at modular this
    omega

theorem isRank_dim [DecidableEq α] (v : α → E) : IsRank fun A => dim (spanOf v A) := by
  simpa using isRank_dimOver v ⊥

/-- The forms `v e` with `e ∈ A` are independent modulo `X`. -/
def IndependentOver (X : Space E) (v : α → E) (A : Finset α) : Prop := LinearIndepOn 𝔽₂ (X.mkQ ∘ v) A

theorem independentOver_iff : IndependentOver X v A ↔ #A ≤ dimOver (spanOf v A) X := by
  conv_rhs => rw [← X.ker_mkQ, ← dim_map, map_spanOf, spanOf, Set.image_eq_range, ← Fintype.card_coe]
  exact linearIndependent_iff_card_le_finrank_span

theorem IndependentOver.dim_sup (h : IndependentOver X v A) : dim (X ⊔ spanOf v A) = dim X + #A := by
  rw [← dimOver_add_dim, add_comm, (independentOver_iff.1 h).antisymm ((dimOver_le_dim _ X).trans (dim_spanOf_le v A))]

omit [Finite E] in
theorem IndependentOver.mono (h : IndependentOver Y v B) (hXY : X ≤ Y) (hAB : A ⊆ B) : IndependentOver X v A :=
  LinearIndepOn.of_comp (Submodule.factor hXY) (LinearIndepOn.mono h (coe_subset.2 hAB))

omit [Finite E] in
/-- Every set of forms contains a basis of its span modulo `X`. -/
theorem exists_basis_over (X : Space E) (v : α → E) (A : Finset α) :
    ∃ I ⊆ A, IndependentOver X v I ∧ X ⊔ spanOf v I = X ⊔ spanOf v A := by
  obtain ⟨I, sub, -, spans, independent⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty 𝔽₂ (X.mkQ ∘ v)) (Set.empty_subset (A : Set α))
  lift I to Finset α using A.finite_toSet.subset sub
  refine ⟨I, sub, independent, ?_⟩
  simp only [← X.comap_map_mkQ, map_spanOf]
  exact congrArg _ ((spanOf_mono sub).antisymm (Submodule.span_le.2 spans))

end DenseCNF
