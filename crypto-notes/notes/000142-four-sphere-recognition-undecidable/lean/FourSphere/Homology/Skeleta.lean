import FourSphere.Homology.Chains
import FourSphere.Homology.Potentials
import FourSphere.Homology.Thin
import FourSphere.Homology.Walls
import FourSphere.Homotopy.Equivalence

/-!
# Removing a skeleton from a triangulated 4-manifold

In a chart, the `d`-skeleton is thin. So the manifold is still connected on a small scale without its triangles, which
makes the link of a triangle connected, and it is still simply connected on a small scale without its edges.
-/
namespace FourSphere.Homology

open Set Metric

variable {K : SimplicialComplex} {d : ℕ} {x : ℕ → ℝ} {V : Set (ℕ → ℝ)}

/-- The complement of the `d`-skeleton. -/
def offSkeleton (K : SimplicialComplex) (d : ℕ) : Set (ℕ → ℝ) := {x | x ∈ K.space ∧ d + 1 < (support x).card}

theorem isOpenIn_offSkeleton : IsOpenIn (offSkeleton K d) K.space := .of_local (fun _ h => h.1) fun x hx =>
  ⟨openStar (support x), isOpen_openStar, (mem_openStar hx.1).2 subset_rfl,
    fun _ hy => ⟨hy.2, hx.2.trans_le (Finset.card_le_card ((mem_openStar hy.2).1 hy.1))⟩⟩

theorem thin_skeleton {χ : R 4 → ℕ → ℝ} (chart : IsChart χ K.space) (d : ℕ) :
    Thin d (ball 0 1 \ χ ⁻¹' offSkeleton K d) := by
  classical
  obtain ⟨U, hU, ψ, -, ⟨pieces, cover, affine⟩, maps, -, inv⟩ := chart
  choose! A eq using fun P hP => (affine P hP).2
  let flat (P : Set (ℕ → ℝ)) (σ : Finset ℕ) := affineSpan ℝ (σ.image fun v => A P (barycentre {v}) : Set (R 4))
  refine ⟨_, pieces.finite_toSet.image2 flat K.faces.finite_toSet, fun y hy => ?_⟩
  have space := hU.subset (maps hy.1)
  have mem := mem_simplex_support space
  obtain ⟨P, hP, inP⟩ := cover _ (maps hy.1)
  refine ⟨flat P (support (χ y)), mem_image2_of_mem hP (support_mem_faces space), ?_, ?_⟩
  · have few : ¬d + 1 < (support (χ y)).card := fun h => hy.2 ⟨space, h⟩
    obtain ⟨n, card⟩ := Nat.exists_eq_add_one.2 (support_nonempty space).card_pos
    rw [direction_affineSpan]
    exact (finrank_vectorSpan_image_finset_le ℝ _ _ card).trans (by omega)
  · have spanned := ((flat P (support (χ y))).convex.affine_preimage (A P)).sum_mem (z := fun v => barycentre {v})
      (fun v _ => mem.1 v) mem.2.2 fun v hv => mem_affineSpan ℝ (Finset.mem_image_of_mem _ hv)
    rwa [← eq_sum_vertices mem, mem_preimage, ← eq P hP ⟨maps hy.1, inP⟩, inv.1 hy.1] at spanned

/-- Each point has small neighbourhoods that are connected without the 2-skeleton, and simply connected without the
1-skeleton. -/
theorem exists_small_nhds (manifold : IsPLManifold 4 K.space) (d : ℕ) (hx : x ∈ K.space) (hV : IsOpen V) (mem : x ∈ V) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ offSkeleton K d ⊆ V ∧ (d = 2 → IsPathConnected (W ∩ offSkeleton K d)) ∧
      (d = 1 → IsSimplyConnected (W ∩ offSkeleton K d)) := by
  obtain ⟨χ, chart, rfl⟩ := manifold x hx
  have emb := chart.isOpenEmb K.isFiniteDimensional
  have isOpen {U} (hU : IsOpenIn U K.space) := (isOpenIn_preimage emb.continuousOn emb.mapsTo hU).isOpen isOpen_ball
  obtain ⟨r, pos, small⟩ := Metric.isOpen_iff.1 (isOpen ⟨V, hV, rfl⟩) 0 ⟨⟨mem, hx⟩, mem_ball_self one_pos⟩
  obtain ⟨W, hW, image⟩ := emb.isOpenIn (ball 0 r) (.of_isOpen isOpen_ball fun _ h => (small h).2)
  have rest : ball 0 r \ (ball 0 1 \ χ ⁻¹' offSkeleton K d) = ball 0 r ∩ (χ ⁻¹' offSkeleton K d ∩ ball 0 1) :=
    Set.ext fun y => and_congr_right fun h => by simp only [mem_sdiff, mem_inter_iff, (small h).2]; tauto
  have eq : W ∩ offSkeleton K d = χ '' (ball 0 r \ (ball 0 1 \ χ ⁻¹' offSkeleton K d)) := by
    refine rest ▸ Subset.antisymm (fun z hz => ?_) fun _ ⟨y, hy, e⟩ => e ▸ ⟨(image.subset ⟨y, hy.1, rfl⟩).1, hy.2.1⟩
    obtain ⟨y, hy, rfl⟩ := image.symm.subset ⟨hz.1, hz.2.1⟩
    exact ⟨y, ⟨hy, hz.2, (small hy).2⟩, rfl⟩
  have sub : ball 0 r \ (ball 0 1 \ χ ⁻¹' offSkeleton K d) ⊆ ball 0 1 := fun _ h => (small h.1).2
  refine ⟨W, hW, (image.subset ⟨0, mem_ball_self pos, rfl⟩).1, eq ▸ ⟨fun _ ⟨y, hy, e⟩ => e ▸ (small hy.1).1.1, ?_, ?_⟩⟩
  · rintro rfl
    exact ((thin_skeleton chart 2).isPathConnected (convex_ball 0 r) isOpen_ball ⟨0, mem_ball_self pos⟩).image'
      (emb.continuousOn.mono sub)
  · rintro rfl
    have simple := (thin_skeleton chart 1).isSimplyConnected (convex_ball 0 r) isOpen_ball ⟨0, mem_ball_self pos⟩
      (rest ▸ isOpen_ball.inter (isOpen isOpenIn_offSkeleton))
    exact (emb.isPiOneIso sub simple.isPathConnected).isSimplyConnected_iff.1 simple

theorem HasPotentials.offEdges (h : HasPotentials K.space) (manifold : IsPLManifold 4 K.space) :
    HasPotentials (offSkeleton K 1) :=
  h.restrict isOpenIn_offSkeleton fun _ hx _ hV mem =>
    (exists_small_nhds manifold 1 hx hV mem).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2 rfl⟩

/-- **The link of a triangle is connected**: a function on the tetrahedra around it is constant if it is constant within
each face. -/
theorem eq_around_triangle {β : Type} (manifold : IsPLManifold 4 K.space) {t : Finset ℕ} (card : t.card = 3)
    (f : Finset ℕ → β)
    (h : ∀ σ ∈ K.faces, ∀ τ ⊆ σ, ∀ τ' ⊆ σ, t ⊆ τ → t ⊆ τ' → τ.card = 4 → τ'.card = 4 → f τ = f τ')
    {τ τ' : Finset ℕ} (hτ : τ ∈ level K 4) (hτ' : τ' ∈ level K 4) (sub : t ⊆ τ) (sub' : t ⊆ τ') : f τ = f τ' := by
  rw [mem_level] at hτ hτ'
  have centre := barycentre_mem_simplex (σ := t) (Finset.card_pos.1 (by omega))
  obtain ⟨W, hW, mem, star, connected, -⟩ := exists_small_nhds manifold 2 ⟨τ, hτ.1, simplex_mono sub centre⟩
    isOpen_openStar (barycentre_mem_openStar subset_rfl)
  choose! pick above below four using fun x (hx : x ∈ W ∩ offSkeleton K 2) =>
    Finset.exists_subsuperset_card_eq (n := 4) ((mem_openStar hx.2.1).1 (star hx)) (by omega) hx.2.2
  have point {τ} (hτ : τ ∈ K.faces ∧ τ.card = 4) (sub : t ⊆ τ) : ∃ x ∈ W ∩ offSkeleton K 2, pick x = τ := by
    obtain ⟨x, inW, hx, rfl⟩ := exists_interior_point hW mem (simplex_mono sub centre)
    have hx : x ∈ W ∩ offSkeleton K 2 := ⟨inW, ⟨_, hτ.1, hx⟩, by omega⟩
    exact ⟨x, hx, Finset.eq_of_subset_of_card_le (below x hx) (by rw [four x hx, hτ.2])⟩
  obtain ⟨x, hx, rfl⟩ := point hτ sub
  obtain ⟨y, hy, rfl⟩ := point hτ' sub'
  exact eq_of_isPreconnected (f ∘ pick) (connected rfl).isConnected.2 (fun _ h => h.2.1) hx hy fun a ha b hb le =>
    h _ (support_mem_faces hb.2.1) _ ((below a ha).trans le) _ (below b hb)
      (above a ha) (above b hb) (four a ha) (four b hb)

end FourSphere.Homology
