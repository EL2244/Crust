import Lueck.Topology.Complexes

/-!
# The polyhedron of a finite complex is a model of it

Put the `n` vertices at the vectors of a basis. The carrier of a point consists of the vertices at which its coordinate
is at least `1 / n`. The points whose carriers lie in a face form a neighbourhood of that face, which retracts onto it
along straight lines.
-/

noncomputable section

open Function Module Topology

namespace Lueck

/-- Two maps into a subset of a vector space are homotopic if the segments between them stay in the subset. -/
theorem homotopic_of_segment_subset {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    {A : Set E} {f g : C(Y, A)} (h : ∀ y, segment ℝ (f y).val (g y).val ⊆ A) : f.Homotopic g :=
  ⟨{ toFun z := ⟨(1 - z.1.val) • (f z.2).val + z.1.val • (g z.2).val,
       h z.2 ⟨_, _, sub_nonneg.2 z.1.2.2, z.1.2.1, sub_add_cancel _ _, rfl⟩⟩
     continuous_toFun := by fun_prop
     map_zero_left := by simp
     map_one_left := by simp }⟩

section Coordinates

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)

/-- The polyhedron, in barycentric coordinates. -/
def realization : Set (V → ℝ) := {x ∈ stdSimplex ℝ V | Spans K (support x)}

/-- The points of the polyhedron whose coordinates outside `s` are less than `1 / n`. -/
def nearFace (s : Finset V) : Set (V → ℝ) := {x ∈ realization K | ∀ v ∉ s, x v < (Fintype.card V : ℝ)⁻¹}

variable {K} {s : Finset V} {x y : V → ℝ}

theorem exists_large_coordinate (hx : x ∈ stdSimplex ℝ V) : ∃ v, (Fintype.card V : ℝ)⁻¹ ≤ x v := by
  have : Nonempty V := not_isEmpty_iff.1 fun _ => by simpa using hx.2
  simpa using Finset.exists_le_of_sum_le (f := fun _ => (Fintype.card V : ℝ)⁻¹) (g := x) Finset.univ_nonempty
    (by simp [hx.2])

theorem inv_card_pos (v : V) : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨v⟩))

theorem segment_subset_nearFace (hx : x ∈ nearFace K s) (hy : y ∈ nearFace K s) (h : Spans K (support x ∪ support y)) :
    segment ℝ x y ⊆ nearFace K s := by
  rintro _ ⟨a, b, ha, hb, sum, rfl⟩
  refine ⟨⟨convex_stdSimplex ℝ V hx.1.1 hy.1.1 ha hb sum, h.mono ?_⟩,
    fun v hv => convex_Iio (Fintype.card V : ℝ)⁻¹ (hx.2 v hv) (hy.2 v hv) ha hb sum⟩
  exact (support_add _ _).trans (Set.union_subset_union (support_const_smul_subset a x) (support_const_smul_subset b y))

/-- Move each point straight to the face, by dropping its other coordinates, and from there straight to a vertex. -/
theorem contractibleSpace_nearFace (hs : s ∈ K) : ContractibleSpace (nearFace K s) := by
  classical
  have face {x : V → ℝ} (hx : x ∈ stdSimplex ℝ V) (sub : support x ⊆ s) : x ∈ nearFace K s :=
    ⟨⟨hx, s, hs, sub⟩, fun v hv => (support_subset_iff'.1 sub v hv).trans_lt (inv_card_pos v)⟩
  have mass (x : nearFace K s) : 0 < ∑ v ∈ s, x.1 v := by
    obtain ⟨v, large⟩ := exists_large_coordinate x.2.1.1
    exact Finset.sum_pos' (fun v _ => x.2.1.1.1 v)
      ⟨v, by_contra fun hv => (x.2.2 v hv).not_ge large, (inv_card_pos v).trans_le large⟩
  let drop (x : nearFace K s) (v : V) : ℝ := (if v ∈ s then x.1 v else 0) / ∑ v ∈ s, x.1 v
  have inside (x) : support (drop x) ⊆ s ∩ support x.1 := fun v hv => by simpa using (div_ne_zero_iff.1 hv).1
  have simplex (x) : drop x ∈ stdSimplex ℝ V :=
    ⟨fun v => div_nonneg (ite_nonneg (x.2.1.1.1 v) le_rfl) (mass x).le, by simp [drop, ← Finset.sum_div, (mass x).ne']⟩
  have coordinate (v : V) : Continuous fun x : nearFace K s => x.1 v := (continuous_apply v).comp continuous_subtype_val
  let retract : C(nearFace K s, nearFace K s) :=
    { toFun x := ⟨drop x, face (simplex x) fun _ hv => (inside x hv).1⟩
      continuous_toFun := .subtype_mk (continuous_pi fun v => ((coordinate v).if_const _ continuous_const).div
        (continuous_finsetSum _ fun v _ => coordinate v) fun x => (mass x).ne') _ }
  obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces hs).1
  have vertex : support (Pi.single u (1 : ℝ)) ⊆ s := by simpa
  refine (contractible_iff_id_nullhomotopic _).2
    ⟨⟨_, face (single_mem_stdSimplex ℝ u) vertex⟩, .trans (g := retract) ?_ ?_⟩
  all_goals refine homotopic_of_segment_subset fun x => segment_subset_nearFace (Subtype.prop _) (Subtype.prop _) ?_
  · exact x.2.1.2.mono (Set.union_subset le_rfl fun _ hv => (inside x hv).2)
  · exact ⟨s, hs, Set.union_subset (fun _ hv => (inside x hv).1) vertex⟩

/-- A space that has barycentric coordinates is a model. -/
theorem nonempty_model {X : Type} [TopologicalSpace X] {f : X → V → ℝ} (embedding : IsEmbedding f)
    (range : Set.range f = realization K) : Nonempty (Model K X) := by
  let carrier (x : X) : Finset V := {v | (Fintype.card V : ℝ)⁻¹ ≤ f x v}
  have mem (x : X) : f x ∈ realization K := range ▸ Set.mem_range_self x
  have small (x : X) (s : Finset V) : carrier x ⊆ s ↔ ∀ v ∉ s, f x v < (Fintype.card V : ℝ)⁻¹ :=
    Finset.subset_iff.trans (forall_congr' fun v => by simp [carrier, ← not_le, not_imp_not])
  refine ⟨carrier, fun x => ?_, fun s _ => ?_, fun s hs => ?_⟩
  · obtain ⟨simplex, s, hs, sub⟩ := mem x
    exact (K.isRelLowerSet_faces hs).2 (fun v hv => sub ((inv_card_pos v).trans_le (Finset.mem_filter.1 hv).2).ne')
      ((exists_large_coordinate simplex).imp (by simp [carrier]))
  · simp only [small, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply v).comp embedding.continuous) continuous_const
  · rw [show {x | carrier x ⊆ s} = f ⁻¹' nearFace K s from
      Set.ext fun x => (small x s).trans (and_iff_right (mem x)).symm]
    have := contractibleSpace_nearFace hs
    exact (embedding.homeomorphOfSubsetRange (s := nearFace K s) fun _ hx => range ▸ hx.1).contractibleSpace

variable {E : Type} [AddCommGroup E] [Module ℝ E] (b : Basis V ℝ E)

theorem mem_convexHull_basis {x : E} :
    x ∈ convexHull ℝ (b '' s) ↔ b.equivFun x ∈ stdSimplex ℝ V ∧ support (b.equivFun x) ⊆ s := by
  classical
  refine ⟨fun hx => ⟨?_, ?_⟩, fun ⟨⟨nonneg, sum⟩, sub⟩ => ?_⟩
  · refine convexHull_min ?_ ((convex_stdSimplex ℝ V).linear_preimage b.equivFun.toLinearMap) hx
    rintro _ ⟨v, -, rfl⟩
    simpa [Finsupp.single_eq_pi_single] using single_mem_stdSimplex ℝ v
  · simpa using b.mem_span_image.1 (convexHull_min Submodule.subset_span (Submodule.convex _) hx)
  · have zero (v : V) (_ : v ∈ Finset.univ) (hv : v ∉ s) := support_subset_iff'.1 sub v hv
    rw [← b.sum_equivFun x, ← Finset.sum_subset s.subset_univ fun v h hv => by rw [zero v h hv, zero_smul]]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => nonneg v) ((Finset.sum_subset s.subset_univ zero).trans sum)
      fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

end Coordinates

/-- A finite complex is realized by a polyhedron whose faces have the same sizes. -/
theorem exists_polyhedron {V : Type} [Finite V] (K : AbstractSimplicialComplex V) :
    ∃ (n : ℕ) (P : Geometry.SimplicialComplex ℝ (Fin n → ℝ)),
      P.faces.Finite ∧ Finset.card '' P.faces = Finset.card '' K.faces ∧ Nonempty (Model K P.space) := by
  have := Fintype.ofFinite V
  let b := (Pi.basisFun ℝ _).reindex (Fintype.equivFin V).symm
  let P := Geometry.SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) (K.toPreAbstractSimplicialComplex.map b) <|
    b.linearIndependent.affineIndependent.range.mono <| Set.iUnion₂_subset <| by rintro _ ⟨s, -, rfl⟩; simp
  have faces : P.faces = Finset.image b '' K.faces := rfl
  have space : P.space = b.equivFun ⁻¹' realization K := by
    ext x
    simp only [P.mem_space_iff, faces, Set.exists_mem_image, Finset.coe_image, mem_convexHull_basis]
    exact ⟨fun ⟨s, hs, simplex, sub⟩ => ⟨simplex, s, hs, sub⟩, fun ⟨simplex, s, hs, sub⟩ => ⟨s, hs, simplex, sub⟩⟩
  refine ⟨_, P, K.faces.toFinite.image _, ?_,
    nonempty_model (f := b.equivFun ∘ Subtype.val) (b.equivFunL.toHomeomorph.isEmbedding.comp .subtypeVal) ?_⟩
  · simp only [faces, Set.image_image, Finset.card_image_of_injective _ b.injective]
  · rw [Set.range_comp, Subtype.range_coe, space, Set.image_preimage_eq _ b.equivFun.surjective]

end Lueck
