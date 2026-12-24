import FourSphere.Main
import FourSphere.Homology.Examples
import FourSphere.Consequences.Example
import FourSphere.Consequences.Combinatorial

/-!
# The definitions behave as they should

Further examples are in `Homology.Examples` (complexes that are not homology spheres), `Consequences.Example` (a sphere that
is exactly one bistellar move from the standard one), `Consequences.Smoothing` (a smooth triangulation of the round sphere),
`Consequences.Combinatorial` (PL manifolds are the complexes whose vertex links are spheres) and `Consequences.Balls` (knots
that bound a ball).
-/
namespace FourSphere

open Complexity SimplicialComplex

/-! ## Spaces -/

/-- PL homeomorphic complexes are homeomorphic. -/
theorem homeomorphic_of_plHomeomorphic {K L : SimplicialComplex} (h : PLHomeomorphic K.space L.space) :
    Nonempty (K.space ≃ₜ L.space) := h.nonempty_homeomorph K.isFiniteDimensional L.isFiniteDimensional

/-- A homeomorphism need not be piecewise linear: the square is affine on no three points. -/
theorem not_isPLOn_sq : ¬IsPLOn (fun t : ℝ => t ^ 2) (Set.Icc 0 1) := by
  rintro ⟨pieces, cover, affine⟩
  obtain ⟨P, hP, infinite⟩ : ∃ P ∈ pieces, (Set.Icc 0 1 ∩ P).Infinite := by
    by_contra! finite
    exact Set.Icc_infinite (zero_lt_one' ℝ) <| (pieces.finite_toSet.biUnion finite).subset fun x hx =>
      let ⟨P, hP, mem⟩ := cover x hx
      Set.mem_biUnion hP ⟨hx, mem⟩
  obtain ⟨-, A, eq⟩ := affine P hP
  have form (t : ℝ) : A t = A.linear 1 * t + A 0 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    simpa using A.map_vadd 0 t
  refine infinite ((Polynomial.rootSet_finite (.X ^ 2 - .C (A.linear 1) * .X - .C (A 0)) ℝ).subset fun t ht => ?_)
  refine Polynomial.mem_rootSet.2 ⟨fun zero => ?_, ?_⟩
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (·.coeff 2) zero
  · have := (eq ht).trans (form t)
    simp only at this
    simp [this]

/-- The solid 4-simplex is not a PL manifold, because it has a boundary. -/
theorem solid_simplex_not_manifold :
    ¬IsPLManifold 4 (space ⟨(Finset.range 5).powerset,
      fun _ hσ _ h => Finset.mem_powerset.2 (h.trans (Finset.mem_powerset.1 hσ))⟩) := by
  intro manifold
  obtain ⟨σ₁, σ₂, ne, sides⟩ := Homology.exists_two_sides manifold (τ := Finset.range 4) (by decide) (by decide)
  have only : ∀ σ ∈ (Finset.range 5).powerset, Finset.range 4 ⊂ σ → σ = Finset.range 5 := by decide +kernel
  have (σ) (h : σ = σ₁ ∨ σ = σ₂) : σ = Finset.range 5 := only σ ((sides σ).2 h).1 ((sides σ).2 h).2
  exact ne ((this _ (.inl rfl)).trans (this _ (.inr rfl)).symm)

/-- The standard 3-sphere is not a PL 4-manifold. -/
theorem threeSphere_not_manifold : ¬IsPLManifold 4 (standardSphere 3) := fun manifold => by
  obtain ⟨-, σ, hσ, card⟩ := TriangulatedManifold.hasDimension ⟨simplexBoundary 4, manifold,
    (isSimplyConnected_standardSphere (n := 3) (by norm_num)).isPathConnected⟩
  have := (Finset.mem_filter.1 hσ).2
  omega

/-- The fundamental group of the circle is `ℤ`. -/
theorem circle_group (x) : Nonempty (FundamentalGroup {u : R 2 | ‖u‖ = 1} x ≃* Multiplicative ℤ) :=
  ⟨exists_marking_circle.choose.equiv x⟩

/-- The standard 4-sphere is a simply connected PL manifold, with the homology of a sphere. -/
theorem standard_sphere : IsPLManifold 4 (standardSphere 4) ∧ IsSimplyConnected (standardSphere 4) ∧
    (simplexBoundary 5).HasHomologyOfSphere 4 :=
  have simple := isSimplyConnected_standardSphere (n := 4) (by norm_num)
  ⟨fourSphere.2.1, simple,
    hasHomologyOfSphere_of_perfect fourSphere (simple.nonempty_marking (G := Unit)).some
      inferInstance euler_standardSphere_four⟩

/-- Some 2-knots are unknotted, and some are not. -/
theorem both_kinds_of_knot : (∃ K : TwoKnot, K.1.IsUnknotted) ∧ ∃ K : TwoKnot, ¬K.1.IsUnknotted := by
  constructor <;> by_contra none <;> refine unknot_unrecognizable.1 (decidableFrom_data.2 ?_)
  · exact IsDecidable.congr (A := {_K | False}) (by computable) (by simpa using none)
  · exact IsDecidable.congr (A := {_K | True}) (by computable) (by simpa using none)

/-- The complex of a 2-knot subdivides the boundary of the 5-simplex: each simplex lies in a face, and the complex and the
subcomplex are PL spheres. -/
theorem PlacedPair.IsTwoKnot.subdivision {P : PlacedPair} (h : P.IsTwoKnot) :
    (∀ σ ∈ P.complex.faces, ∃ i < 6, ∀ v ∈ σ, P.place (Pi.single v 1) i = 0) ∧
    PLHomeomorphic P.complex.space (standardSphere 4) ∧ PLHomeomorphic P.subcomplex.space (standardSphere 2) := by
  let A : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ := ⟨⟨P.place, fun _ _ => by ext; simp [PlacedPair.place, add_mul, Finset.sum_add_distrib]⟩,
    fun _ _ => by ext; simp [PlacedPair.place, mul_assoc, Finset.mul_sum]⟩
  have model := (verticesBelow_simplexBoundary (n := 5)).isPLHomeomorphism_truncate
  have sub : P.subcomplex.space ⊆ P.complex.space := fun _ ⟨σ, hσ, hx⟩ => ⟨σ, h.subset hσ, hx⟩
  have knot : P.knot ⊆ standardSphere 4 := (h.subdivides.mapsTo.mono_left sub).image_subset
  refine ⟨fun σ hσ => ?_,
    (plHomeomorphic_of_bijOn ((truncate 6).comp A) (model.bijOn.comp h.subdivides)).trans (.symm ⟨_, model⟩),
    ((plHomeomorphic_of_bijOn ((truncate 6).comp A) ((model.subset knot).bijOn.comp
      (h.subdivides.injOn.mono sub).bijOn_image)).trans (.symm ⟨_, model.subset knot⟩)).trans h.sphere⟩
  obtain rfl | ne := σ.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  have card : (0 : ℝ) < σ.card := by simpa using ne
  obtain ⟨τ, hτ, -, zero, -⟩ := h.subdivides.mapsTo (x := (σ.card : ℝ)⁻¹ • ∑ v ∈ σ, Pi.single v 1)
    ⟨σ, hσ, fun u => by simp [Pi.single_apply]; positivity, fun u hu => by simp [Pi.single_apply, hu],
      by simp +contextual [Pi.single_apply, card.ne']⟩
  obtain ⟨i, hi, no⟩ := Finset.not_subset.1 fun sub : Finset.range 6 ⊆ τ => by
    simpa using (Finset.card_le_card sub).trans (Finset.mem_filter.1 hτ).2
  have : ∑ v ∈ σ, A (Pi.single v 1) i = 0 := by
    have : A _ i = 0 := zero i no
    simpa [card.ne'] using this
  exact ⟨i, Finset.mem_range.1 hi, (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    Finset.sum_nonneg fun u _ => mul_nonneg (by simp [Pi.single_apply, ite_nonneg]) (by positivity)).1 this⟩

/-- The group of an unknot has solvable word problem. -/
theorem PlacedPair.IsUnknotted.solvable {K : PlacedPair} (h : K.IsUnknotted) (x : K.complement) :
    ¬HasUnsolvableWordProblem (FundamentalGroup K.complement x) := by
  intro unsolvable
  obtain ⟨n, g, -, no⟩ := unsolvable.of_mulEquiv (h.group x).some
  let e (a : Fin n × Bool) : ℤ := cond a.2 (g a.1).toAdd (-(g a.1).toAdd)
  have he : TuringComputable e := by computable
  refine no <| computablePred_iff_isDecidable.2 <|
    IsDecidable.congr (A := {w : Word n | (w.map e).sum = 0}) (by computable) fun w => ?_
  have : (FreeGroup.lift g (.mk w)).toAdd = (w.map e).sum := by
    rw [FreeGroup.lift_mk, toAdd_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun ⟨_, b⟩ _ => by cases b <;> rfl)
  exact toAdd_eq_zero.symm.trans (by rw [this]; rfl)

/-! ## Algorithms can read their inputs -/

/-- Different knots have different data, so an algorithm is told everything about its input. -/
theorem PlacedPair.data_injective : Function.Injective PlacedPair.data := by
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ ⟨⟩; rfl

/-- An algorithm can test whether a triangulated manifold has Euler characteristic 2. The count includes the empty face. -/
theorem euler_characteristic_decidable : DecidableFrom (·.1.faces) {M : TriangulatedManifold 4 |
    (M.1.faces.filter (·.card % 2 = 1)).card = (M.1.faces.filter (·.card % 2 = 0)).card + 1} := by
  have := turingComputable_faces
  rw [decidableFrom_faces]
  computable

/-- An algorithm can count the simplices of a knot. -/
theorem size_of_knot_computable : ComputableFrom (fun K : TwoKnot => K.1.data) fun K => K.1.subcomplex.faces.card :=
  have count : Computable fun p : Finset (Finset ℕ) × Finset (Finset ℕ) × List (List ℕ) × ℕ => p.2.1.card :=
    TuringComputable.computable (by computable)
  ⟨_, count.partrec, fun _ => Part.mem_some _⟩

/-! ## Bistellar moves -/

/-- Every bistellar move can be undone by another. -/
theorem bistellarMove_symm {K L : SimplicialComplex} : BistellarMove K L → BistellarMove L K := by
  rintro ⟨A, B, hA, hB, disj, notFace, link, faces⟩
  have notSub : ¬B ⊆ A := fun h => by
    obtain ⟨b, hb⟩ := hB
    exact Finset.disjoint_left.1 disj (h hb) hb
  have absent (σ) (h : B ⊆ σ) : σ ∉ K.faces := fun hσ => notFace (K.down_closed σ hσ B h)
  refine ⟨B, A, hB, hA, disj.symm, ?_, fun σ h => ?_, fun σ => ?_⟩
  · rw [faces]; have := Finset.Subset.refl A; tauto
  · rw [faces, Finset.union_comm B A]; have := absent σ h; tauto
  · rw [faces, Finset.union_comm B A]; have := absent σ; have := link σ; tauto

/-- Whenever the link of `A` is the boundary of a simplex `B` that is not a face, the move can be made. -/
theorem exists_bistellarMove (K : SimplicialComplex) (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty)
    (disj : Disjoint A B) (notFace : B ∉ K.faces) (link : ∀ σ, A ⊆ σ → (σ ∈ K.faces ↔ σ ⊂ A ∪ B)) :
    ∃ L, BistellarMove K L := by
  classical
  have mem (σ) : σ ∈ K.faces.filter (¬A ⊆ ·) ∪ (A ∪ B).powerset.filter (fun σ => B ⊆ σ ∧ σ ⊂ A ∪ B) ↔
      (σ ∈ K.faces ∧ ¬A ⊆ σ) ∨ (B ⊆ σ ∧ σ ⊂ A ∪ B) := by
    have : σ ⊂ A ∪ B → σ ⊆ A ∪ B := fun h => le_of_lt h
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]; tauto
  refine ⟨⟨_, fun σ hσ τ h => (mem τ).2 ?_⟩, A, B, hA, hB, disj, notFace, link, mem⟩
  rcases (mem σ).1 hσ with ⟨hσ, n⟩ | ⟨hBσ, lt⟩
  · exact .inl ⟨K.down_closed σ hσ τ h, fun a => n (a.trans h)⟩
  · by_cases hBτ : B ⊆ τ
    · exact .inr ⟨hBτ, lt_of_le_of_lt h lt⟩
    · refine .inl ⟨K.down_closed (A ∪ τ) ((link _ Finset.subset_union_left).2 ?_) τ Finset.subset_union_right,
        fun a => not_le_of_gt lt (Finset.union_subset (a.trans h) hBσ)⟩
      refine lt_of_le_not_ge (Finset.union_subset Finset.subset_union_left (h.trans (le_of_lt lt))) fun c => hBτ fun b hb => ?_
      rcases Finset.mem_union.1 (c (Finset.mem_union_right A hb)) with a | t
      · exact absurd hb (Finset.disjoint_left.1 disj a)
      · exact t

end FourSphere
