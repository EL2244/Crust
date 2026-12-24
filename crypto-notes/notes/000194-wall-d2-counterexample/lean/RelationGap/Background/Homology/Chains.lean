import RelationGap.Background.Homology.FormalSums

/-!
# Chains in subspaces, and relative homology

The chains of a subspace are regarded as chains of the ambient space. The relative homology group Hₙ(B, A) is
`relCycles B A n` modulo `relBoundaries B A n`. We argue with these two subgroups and never form the quotient.
-/

noncomputable section

open Set
open Finsupp (single)

namespace RelationGap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ} {A B C : Set X}

/-- Membership in a subgroup, up to rearranging a sum. -/
theorem mem_of_rearrange {M : Type} [AddCommGroup M] [Module ℤ M] {S : Submodule ℤ M} {x y : M} (h : x ∈ S)
    (e : x = y := by abel) : y ∈ S := e ▸ h

/-! ## Combinations of simplices of a given kind -/

/-- The chains whose simplices all have the property `P`. -/
def spanned (P : C(Δ n, X) → Prop) : Submodule ℤ (Chain X n) := Finsupp.supported ℤ ℤ {σ | P σ}

section Spanned

variable {P Q : C(Δ n, X) → Prop} {z : Chain X n} {M : Type} [AddCommGroup M] [Module ℤ M]

theorem mem_spanned : z ∈ spanned P ↔ ∀ σ, z σ ≠ 0 → P σ :=
  forall_congr' fun _ => imp_congr_left Finsupp.mem_support_iff

theorem single_mem_spanned {σ : C(Δ n, X)} (h : P σ) : single σ 1 ∈ spanned P := Finsupp.single_mem_supported ℤ 1 h

theorem spanned_mono (h : ∀ σ, P σ → Q σ) : spanned P ≤ spanned Q := fun _ hz _ hσ => h _ (hz hσ)

/-- To see where a linear map sends a chain, it is enough to look at simplices. -/
theorem apply_mem_of_spanned (L : Chain X n →ₗ[ℤ] M) {S : Submodule ℤ M} (hz : z ∈ spanned P)
    (h : ∀ σ, P σ → L (single σ 1) ∈ S) : L z ∈ S := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine S.sum_mem fun σ hσ => ?_
  rw [← Finsupp.smul_single_one, map_zsmul]
  exact zsmul_mem (h σ (hz hσ)) _

theorem apply_eq_of_spanned (L L' : Chain X n →ₗ[ℤ] M) (hz : z ∈ spanned P)
    (h : ∀ σ, P σ → L (single σ 1) = L' (single σ 1)) : L z = L' z :=
  sub_eq_zero.1 (apply_mem_of_spanned (L - L') (S := ⊥) hz fun σ hσ => sub_eq_zero.2 (h σ hσ))

theorem apply_eq_of_single (L L' : Chain X n →ₗ[ℤ] M) (z : Chain X n) (h : ∀ σ, L (single σ 1) = L' (single σ 1)) :
    L z = L' z :=
  apply_eq_of_spanned (P := fun _ => True) L L' (fun _ _ => trivial) fun σ _ => h σ

end Spanned

/-! ## Images and boundaries -/

theorem Chain.map_map (g : C(Y, Z)) (f : C(X, Y)) (z : Chain X n) :
    Chain.map g (Chain.map f z) = Chain.map (g.comp f) z := Finsupp.mapDomain_comp.symm

@[simp] theorem Chain.map_id (z : Chain X n) : Chain.map (.id X) z = z := Finsupp.mapDomain_id

theorem boundary_map (f : C(X, Y)) (z : Chain X (n + 1)) : boundary (Chain.map f z) = Chain.map f (boundary z) :=
  apply_eq_of_single (boundary ∘ₗ Chain.map f) (Chain.map f ∘ₗ boundary) z fun σ => by
    simp only [LinearMap.comp_apply, Chain.map_single, boundary_single, map_sum, map_smul, ContinuousMap.comp_assoc]

theorem eq_const_of_degree_zero (σ : C(Δ 0, X)) : σ = .const _ (σ (vertex 0)) :=
  ContinuousMap.ext fun _ => congrArg σ (Subsingleton.elim _ _)

theorem boundary_single_one (σ : C(Δ 1, X)) :
    boundary (single σ 1) = single (.const _ (σ (vertex 1))) 1 - single (.const _ (σ (vertex 0))) 1 := by
  rw [boundary_single, Fin.sum_univ_two, eq_const_of_degree_zero (σ.comp (face 0)),
    eq_const_of_degree_zero (σ.comp (face 1))]
  simp [sub_eq_add_neg]

theorem boundary_single_two (σ : C(Δ 2, X)) :
    boundary (single σ 1) = single (σ.comp (face 0)) 1 - single (σ.comp (face 1)) 1 + single (σ.comp (face 2)) 1 := by
  rw [boundary_single, Fin.sum_univ_three]
  simp [sub_eq_add_neg]

theorem boundary_edge [TopologicalConvexSpace Z] (f : C(Z, X)) (p q : Z) :
    boundary (single (edge f p q) 1) = single (.const _ (f q)) 1 - single (.const _ (f p)) 1 := by
  rw [boundary_single_one, edge_vertex_zero, edge_vertex_one]

theorem boundary_triangle [TopologicalConvexSpace Z] (f : C(Z, X)) (p q r : Z) :
    boundary (single (triangle f p q r) 1) = single (edge f q r) 1 - single (edge f p r) 1 + single (edge f p q) 1 := by
  rw [boundary_single_two, triangle_face_zero, triangle_face_one, triangle_face_two]

/-- The sum of the coefficients of a 0-chain. -/
def augmentation : Chain X 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => 1

@[simp] theorem augmentation_single (σ : C(Δ 0, X)) (m : ℤ) : augmentation (single σ m) = m := by simp [augmentation]

@[simp] theorem augmentation_boundary (z : Chain X 1) : augmentation (boundary z) = 0 :=
  apply_eq_of_single (augmentation ∘ₗ boundary) 0 z fun σ => by simp [boundary_single_one]

theorem boundary_mem_spanned {P : C(Δ (n + 1), X) → Prop} {Q : C(Δ n, X) → Prop} {z : Chain X (n + 1)}
    (hz : z ∈ spanned P) (h : ∀ σ i, P σ → Q (σ.comp (face i))) : boundary z ∈ spanned Q :=
  apply_mem_of_spanned boundary hz fun σ hσ => by
    rw [boundary_single]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_spanned (h σ i hσ))

theorem map_mem_spanned {P : C(Δ n, X) → Prop} {Q : C(Δ n, Y) → Prop} {f : C(X, Y)} {z : Chain X n}
    (hz : z ∈ spanned P) (h : ∀ σ, P σ → Q (f.comp σ)) : Chain.map f z ∈ spanned Q :=
  apply_mem_of_spanned _ hz fun σ hσ => Chain.map_single f σ 1 ▸ single_mem_spanned (h σ hσ)

/-! ## The chains of a subspace -/

def chainsIn (A : Set X) (n : ℕ) : Submodule ℤ (Chain X n) := spanned fun σ => ∀ x, σ x ∈ A

theorem single_mem_chainsIn {σ : C(Δ n, X)} (h : ∀ x, σ x ∈ A) : single σ 1 ∈ chainsIn A n := single_mem_spanned h

theorem chainsIn_mono (h : A ⊆ B) : chainsIn A n ≤ chainsIn B n := spanned_mono fun _ hσ x => h (hσ x)

@[simp] theorem chainsIn_univ : chainsIn (univ : Set X) n = ⊤ := eq_top_iff.2 fun _ _ _ _ _ => trivial

@[simp] theorem chainsIn_empty : chainsIn (∅ : Set X) n = ⊥ :=
  eq_bot_iff.2 fun _ hz => apply_mem_of_spanned .id hz fun _ h => (h (vertex 0)).elim

theorem boundary_mem_chainsIn {z : Chain X (n + 1)} (hz : z ∈ chainsIn A (n + 1)) : boundary z ∈ chainsIn A n :=
  boundary_mem_spanned hz fun _ _ h _ => h _

theorem map_mem_chainsIn {f : C(X, Y)} {A' : Set Y} {z : Chain X n} (hf : ∀ a ∈ A, f a ∈ A') (hz : z ∈ chainsIn A n) :
    Chain.map f z ∈ chainsIn A' n := map_mem_spanned hz fun _ h x => hf _ (h x)

theorem map_mem_chainsIn_of_forall {f : C(X, Y)} {A' : Set Y} (hf : ∀ x, f x ∈ A') (z : Chain X n) :
    Chain.map f z ∈ chainsIn A' n := map_mem_chainsIn (A := univ) (fun x _ => hf x) (by simp)

/-! ## Relative cycles and boundaries -/

/-- The chains in B whose boundary is in A. -/
def relCycles (B A : Set X) : (n : ℕ) → Submodule ℤ (Chain X n)
  | 0 => chainsIn B 0
  | n + 1 => chainsIn B (n + 1) ⊓ (chainsIn A n).comap boundary

/-- The sums of a chain in A and the boundary of a chain in B. -/
def relBoundaries (B A : Set X) (n : ℕ) : Submodule ℤ (Chain X n) := chainsIn A n ⊔ (chainsIn B (n + 1)).map boundary

theorem mem_relCycles_succ {z : Chain X (n + 1)} :
    z ∈ relCycles B A (n + 1) ↔ z ∈ chainsIn B (n + 1) ∧ boundary z ∈ chainsIn A n := Iff.rfl

theorem relCycles_le_chainsIn : relCycles B A n ≤ chainsIn B n := by cases n; exacts [le_rfl, inf_le_left]

theorem chainsIn_le_relBoundaries : chainsIn A n ≤ relBoundaries B A n := le_sup_left

theorem boundary_mem_relBoundaries {y : Chain X (n + 1)} (hy : y ∈ chainsIn B (n + 1)) :
    boundary y ∈ relBoundaries B A n := Submodule.mem_sup_right ⟨y, hy, rfl⟩

theorem mem_relBoundaries {z : Chain X n} :
    z ∈ relBoundaries B A n ↔ ∃ y ∈ chainsIn B (n + 1), z - boundary y ∈ chainsIn A n := by
  refine ⟨fun h => ?_, fun ⟨y, hy, h⟩ => ?_⟩
  · obtain ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨y, hy, mem_of_rearrange ha⟩
  · exact mem_of_rearrange (add_mem (chainsIn_le_relBoundaries h) (boundary_mem_relBoundaries hy))

theorem map_mem_relCycles {f : C(X, Y)} {A' B' : Set Y} {z : Chain X n} (hB : ∀ b ∈ B, f b ∈ B') (hA : ∀ a ∈ A, f a ∈ A')
    (hz : z ∈ relCycles B A n) : Chain.map f z ∈ relCycles B' A' n := by
  cases n
  · exact map_mem_chainsIn hB hz
  · exact mem_relCycles_succ.2 ⟨map_mem_chainsIn hB hz.1, boundary_map f z ▸ map_mem_chainsIn hA hz.2⟩

theorem map_mem_relBoundaries {f : C(X, Y)} {A' B' : Set Y} {z : Chain X n} (hB : ∀ b ∈ B, f b ∈ B')
    (hA : ∀ a ∈ A, f a ∈ A') (hz : z ∈ relBoundaries B A n) : Chain.map f z ∈ relBoundaries B' A' n := by
  obtain ⟨y, hy, h⟩ := mem_relBoundaries.1 hz
  exact mem_relBoundaries.2 ⟨_, map_mem_chainsIn hB hy, by simpa [boundary_map] using map_mem_chainsIn hA h⟩

theorem relCycles_mono {A' B' : Set X} (hB : B ⊆ B') (hA : A ⊆ A') : relCycles B A n ≤ relCycles B' A' n :=
  fun z hz => Chain.map_id z ▸ map_mem_relCycles (f := .id X) hB hA hz

theorem relBoundaries_mono {A' B' : Set X} (hB : B ⊆ B') (hA : A ⊆ A') : relBoundaries B A n ≤ relBoundaries B' A' n :=
  fun z hz => Chain.map_id z ▸ map_mem_relBoundaries (f := .id X) hB hA hz

/-- Hₙ(B, A) = 0. -/
def HomologyVanishes (B A : Set X) (n : ℕ) : Prop := relCycles B A n ≤ relBoundaries B A n

/-- From the exact sequence of a triple. -/
theorem HomologyVanishes.trans (h : HomologyVanishes C B n) (h' : HomologyVanishes B A n) (hAB : A ⊆ B) (hBC : B ⊆ C) :
    HomologyVanishes C A n := by
  intro z hz
  obtain ⟨y, hy, hB⟩ := mem_relBoundaries.1 (h (relCycles_mono subset_rfl hAB hz))
  have : z - boundary y ∈ relCycles B A n := by
    cases n
    · exact hB
    · exact mem_relCycles_succ.2 ⟨hB, by simpa using (mem_relCycles_succ.1 hz).2⟩
  exact mem_of_rearrange (add_mem (relBoundaries_mono hBC subset_rfl (h' this)) (boundary_mem_relBoundaries hy))

theorem relCycles_univ_empty : relCycles (univ : Set X) ∅ n = cycles X n := by
  cases n <;> ext <;> simp [relCycles, cycles]

theorem relBoundaries_univ_empty : relBoundaries (univ : Set X) ∅ n = LinearMap.range boundary := by
  ext; simp [relBoundaries]

theorem subsingleton_homology_iff : Subsingleton (Homology X n) ↔ HomologyVanishes (univ : Set X) ∅ n := by
  obtain ⟨q, onto, ker⟩ := exists_homologyClass X n
  rw [HomologyVanishes, relCycles_univ_empty, relBoundaries_univ_empty, subsingleton_iff_forall_eq 0, onto.forall]
  exact (forall_congr' ker).trans Subtype.forall

end RelationGap
