import FourSphere.KnotGroup
import FourSphere.Constructions.Knots
import FourSphere.Constructions.Manifolds
import FourSphere.Surgery.Invariants
import FourSphere.Triangulation.FundamentalGroup
import FourSphere.Homology.Sphere
import FourSphere.Groups.Grushko
import FourSphere.Consequences.Balls
import FourSphere.Consequences.BistellarMoves
import FourSphere.Consequences.FiveManifolds
import FourSphere.Consequences.Smoothing

/-!
# No algorithm recognizes the 4-sphere: the proofs

Everything is put together from four steps.

1. `exists_test`: there is a group `Π`, built from blocks like a row of dominoes, with test elements `u w` that are trivial if
   `w = 1` and otherwise generate a free group together with the meridian (Sections 3 to 6).
2. `Dominoes.isKnotGroup`: such a group is the group of a 2-knot (Proposition 7.2).
3. `IsKnotGroup.exists_manifolds` and `IsKnotGroup.exists_knots`: surgery along the test elements makes the manifolds `Σ_w`
   and the knots `K_w` out of that knot (Section 7.2).
4. `exists_computable_triangulation` and `exists_computable_twoKnots`: an algorithm triangulates them (Section 7.3).
-/
namespace FourSphere

open Set Metric Complexity Monoid Monoid.Coprod

/-! ## Manifolds -/

/-- **The manifolds `N # Σ_w`.** They are `N` if `w = 1`. Their fundamental group is the free product of that of `N` and
a perfect group, which contains a free group if `w ≠ 1`. -/
theorem exists_connected_sums (N : TriangulatedManifold 4) {A : Type} [Group A] (group : Marking N.1.space A) (n : ℕ)
    (relators : List (Word n)) : ∃ M : Word n → TriangulatedManifold 4, TuringComputable M ∧ ∀ w,
      euler (M w).1.space = euler N.1.space ∧ (w ∈ wordProblem relators → PLHomeomorphic (M w).1.space N.1.space) ∧
      ∃ (H : Type) (_ : Group H) (_ : Marking (M w).1.space (A ∗ H)),
        Group.IsPerfect H ∧ (w ∉ wordProblem relators → ContainsFreeGroup H) := by
  obtain ⟨G, _, μ, u, dominoes, test⟩ := exists_test n relators
  obtain ⟨d, X, hX, compact, model, χ, chart⟩ := N.exists_model
  obtain ⟨mX⟩ := model.homotopyEquiv.symm.nonempty_marking group
  obtain ⟨Y, effective, spec⟩ := dominoes.isKnotGroup.exists_manifolds test.computable hX chart mX
  choose surgery cancels groups using spec
  choose S T φ surgery using surgery
  obtain ⟨K, hK, triangulates⟩ := exists_computable_triangulation effective fun w => (surgery w).isCompact compact
  have manifold (w) : IsPLManifold 4 (K w).space := (triangulates w).symm.isPLManifold (.of_coords _) (K w).isFiniteDimensional
    ((surgery w).isPLManifold (model.isPLManifold N.1.isFiniteDimensional (.of_coords X) N.2.1))
  have marking (w) := ((triangulates w).homotopyEquiv.nonempty_marking (groups w).some).some
  refine ⟨fun w => ⟨K w, manifold w, (marking w).isPathConnected⟩, hK, fun w =>
    ⟨?_, fun one => ?_, _, _, marking w, ?_, fun ne => ?_⟩⟩
  · exact (triangulates w).euler_eq.trans (((surgery w).euler_eq compact).trans model.euler_eq.symm)
  · obtain ⟨g, hg⟩ := cancels w (test.trivial w one)
    exact (triangulates w).trans (model.trans hg.plHomeomorphic).symm
  · exact IsQuotientBy.cross_perfect (.mk' _) dominoes.normalClosure_eq_top (test.mem_commutator w)
  · exact IsQuotientBy.cross_containsFreeGroup (.mk' _) (test.free w ne)

/-- The boundary of the 5-simplex, as a triangulated manifold. -/
noncomputable def fourSphere : TriangulatedManifold 4 :=
  ⟨.simplexBoundary 5, isPLManifold_standardSphere 4, (isSimplyConnected_standardSphere (n := 4) (by norm_num)).isPathConnected⟩

/-- **Theorem 1.1.** -/
theorem sphere_reduction : SphereReduction := by
  intro n relators
  obtain ⟨group⟩ := (isSimplyConnected_standardSphere (n := 4) (by norm_num)).nonempty_marking (G := Unit)
  obtain ⟨M, computable, spec⟩ := exists_connected_sums fourSphere group n relators
  refine ⟨M, computable_faces.2 computable, fun w => ?_⟩
  obtain ⟨euler, sphere, H, _, m, perfect, free⟩ := spec w
  have m : Marking (M w).1.space H := m.ofEquiv (.punitCoprod _)
  exact ⟨hasHomologyOfSphere_of_perfect _ m perfect (euler.trans euler_standardSphere_four), sphere,
    fun ne => m.containsFreeGroup (free ne)⟩

/-- **Corollary 1.2.** If `w ≠ 1`, then `N # Σ_w` and `N` have different fundamental groups, by Grushko's theorem. -/
theorem no_manifold_recognizable_in_any_sense : NoManifoldRecognizableInAnySense := by
  intro N same lower upper
  obtain ⟨n, relators, unsolvable⟩ := novikov_boone
  obtain ⟨x, hx⟩ := N.2.2.nonempty
  obtain ⟨group⟩ := N.2.2.nonempty_marking ⟨x, hx⟩
  obtain ⟨M, computable, spec⟩ := exists_connected_sums N group n relators
  refine decidableFrom_faces.not.2 <| not_isDecidable_of_reduction unsolvable M computable fun w => ?_
  obtain ⟨-, standard, H, _, m, -, free⟩ := spec w
  refine ⟨fun one => lower _ (standard one), fun mem => by_contra fun ne => ?_⟩
  have := N.fg group
  have := (free ne).nontrivial
  exact (isEmpty_coprod_mulEquiv _ H).false ((upper _ mem).some.nonempty_mulEquiv m group).some

theorem no_manifold_recognizable : NoManifoldRecognizable := by
  intro N
  have between := no_manifold_recognizable_in_any_sense N
  have homeomorphic (M : TriangulatedManifold 4) (h : PLHomeomorphic M.1.space N.1.space) :=
    h.nonempty_homeomorph M.1.isFiniteDimensional N.1.isFiniteDimensional
  have equivalent (M : TriangulatedManifold 4) (h : Nonempty (M.1.space ≃ₜ N.1.space)) := h.map Homeomorph.toHomotopyEquiv
  exact ⟨between _ (fun _ => id) fun M h => equivalent M (homeomorphic M h), between _ homeomorphic equivalent,
    between _ (fun M h => equivalent M (homeomorphic M h)) fun _ => id⟩

theorem no_smooth_manifold_recognizable : NoSmoothManifoldRecognizable := fun N _ _ _ _ smooth =>
  no_manifold_recognizable_in_any_sense N _ (fun _ h => smooth.of_plHomeomorphic h) fun _ h =>
    ⟨((IsSmoothing.nonempty_homeomorph h).some.trans smooth.nonempty_homeomorph.some.symm).toHomotopyEquiv⟩

/-- **No algorithm recognizes the 4-sphere.** -/
theorem sphere_unrecognizable : SphereUnrecognizable := no_manifold_recognizable fourSphere

theorem round_sphere_unrecognizable : RoundSphereUnrecognizable := by
  refine ⟨no_smooth_manifold_recognizable fourSphere _ isSmoothing_roundSphere, ?_⟩
  obtain ⟨e⟩ := isSmoothing_roundSphere.nonempty_homeomorph
  have same (X : Set (ℕ → ℝ)) : Nonempty (X ≃ₜ RoundSphere) ↔ Nonempty (X ≃ₜ standardSphere 4) :=
    ⟨.map (·.trans e.symm), .map (·.trans e)⟩
  simpa only [same] using sphere_unrecognizable.2.1

/-- **Corollary 7.3.** -/
theorem no_computable_bound_on_moves : NoComputableBoundOnMoves := sphere_reduction.noComputableBoundOnMoves

/-- **Corollary 7.4.** -/
theorem five_manifolds_unrecognizable : FiveManifoldsUnrecognizable := sphere_reduction.fiveManifoldsUnrecognizable

theorem five_manifolds_unrecognizable_in_any_sense : FiveManifoldsUnrecognizableInAnySense :=
  sphere_reduction.fiveManifoldsUnrecognizableInAnySense

/-! ## Knots -/

/-- The group of the unknot is infinite cyclic. -/
theorem PlacedPair.IsUnknotted.group {K : PlacedPair} (h : K.IsUnknotted) (x : K.complement) :
    Nonempty (FundamentalGroup K.complement x ≃* Multiplicative ℤ) := by
  obtain ⟨χ, chart, eq⟩ := h
  obtain ⟨U, ⟨framed, m, -⟩, standard⟩ := exists_unknot
  exact (framed.marking_complement m ⟨1, χ, chart.isOpenEmb (SimplicialComplex.isFiniteDimensional _),
    fun y hy => mem_ball_zero_iff.2 ((standard.subset hy).2.trans_lt (by norm_num)), standard ▸ eq⟩).map (·.equiv x)

/-- **Theorem 1.3.** -/
theorem unknot_reduction : UnknotReduction := by
  intro n relators
  obtain ⟨G, _, μ, u, dominoes, test⟩ := exists_test n relators
  obtain ⟨S, effective, spec⟩ := dominoes.isKnotGroup.exists_knots test.computable
  choose framed unknotted knotted using spec
  obtain ⟨K, computable, spec⟩ := exists_computable_twoKnots effective fun w => ⟨S w, framed w, rfl⟩
  refine ⟨K, computable_data.2 computable, fun w => ?_⟩
  obtain ⟨copy, flat⟩ := spec w
  refine ⟨fun one => ?_, fun ne => ?_⟩
  · obtain ⟨e, he, standard⟩ := unknotted w (test.trivial w one)
    exact flat e he standard
  · obtain ⟨H, _, m, free⟩ := knotted w (test.free w ne)
    exact ((framed w).marking_complement m copy).some.containsFreeGroup free

theorem unknot_unrecognizable_in_any_sense : UnknotUnrecognizableInAnySense := by
  intro unknots lower upper
  obtain ⟨n, relators, unsolvable⟩ := novikov_boone
  obtain ⟨K, computable, spec⟩ := unknot_reduction n relators
  refine decidableFrom_data.not.2 <| not_isDecidable_of_reduction unsolvable K (computable_data.1 computable) fun w =>
    ⟨fun one => lower _ ((spec w).1 one), fun mem => by_contra fun ne => ?_⟩
  obtain ⟨x, free⟩ := (spec w).2 ne
  exact free.not_commutative (upper _ mem x)

/-- **No algorithm decides whether a 2-knot is unknotted.** -/
theorem unknot_unrecognizable : UnknotUnrecognizable :=
  ⟨unknot_unrecognizable_in_any_sense _ (fun _ => id) fun _ h => (PlacedPair.IsUnknotted.boundsBall h).commutative,
    unknot_unrecognizable_in_any_sense _ (fun _ => PlacedPair.IsUnknotted.boundsBall) fun _ =>
      PlacedPair.BoundsBall.commutative⟩

/-- A knot in `ℝ⁴` gives a 2-knot in `S⁴` with the same group. -/
theorem IsKnotGroup.exists_twoKnot {G : Type} [Group G] {μ : G} (h : IsKnotGroup G μ) :
    ∃ K : TwoKnot, Nonempty (Marking K.1.complement G) := by
  obtain ⟨S, framed, m, -⟩ := h
  have effective : Effective fun _ : Unit => core S := by semilinear
  obtain ⟨K, -, spec⟩ := exists_computable_twoKnots effective fun _ => ⟨S, framed, rfl⟩
  exact ⟨K (), framed.marking_complement m (spec ()).1⟩

/-- **Proposition 7.2.** The group `Π` is the group of a 2-knot. -/
theorem exists_twoKnot_knotGroup {m : ℕ} (p : Parameters m) :
    ∃ K : TwoKnot, K.1.complement.Nonempty ∧ ∀ x, Nonempty (FundamentalGroup K.1.complement x ≃* KnotGroup p) :=
  let ⟨K, ⟨m⟩⟩ := (KnotGroup.dominoes p).isKnotGroup.exists_twoKnot
  ⟨K, m.nonempty, fun x => ⟨m.equiv x⟩⟩

/-- **Theorem 1.4.** -/
theorem knot_with_unsolvable_word_problem : KnotWithUnsolvableWordProblem := by
  obtain ⟨n, relators, unsolvable⟩ := novikov_boone
  obtain ⟨G, _, μ, u, dominoes, test⟩ := exists_test n relators
  have : Group.FG G := by
    obtain ⟨S, framed, m, -⟩ := dominoes.isKnotGroup
    exact m.fg (by semilinear)
  obtain ⟨K, ⟨m⟩⟩ := dominoes.isKnotGroup.exists_twoKnot
  obtain ⟨x, hx⟩ := m.nonempty
  exact ⟨K, ⟨x, hx⟩, (test.hasUnsolvableWordProblem unsolvable).of_mulEquiv (m.equiv _).symm⟩

end FourSphere
