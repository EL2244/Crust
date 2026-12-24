import FourSphere.Surgery.Double

/-!
# Surgery on a meridian cancels a block

Surgery on a 2-sphere glues in a tube around a new circle, and surgery on that circle undoes it. We push the circle out
of the new tube, into the complement of the sphere, where it is a meridian. It takes the right framing along.
-/
noncomputable section

namespace FourSphere

open Set

variable {ι E F G : Type} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [Group G] {N : Set E} {S : ι → R 3 × R 2 → E}

/-- The framed meridians of the spheres `S i`, at distance `3/2` from them. -/
def meridians (S : ι → R 3 × R 2 → E) (i : ι) (b : R 2 × R 3) : E := S i (exchange (b.1, fun j => b.2 j + 3 / 2))

theorem norm_shifted {y : R 3} (hy : ‖y‖ ≤ 1 / 8) : ‖fun j => y j + 3 / 2‖ ∈ Ioo (5 / 4 : ℝ) 2 :=
  ⟨lt_of_lt_of_le (by linarith [(coord_bounds hy 0).1]) (coord_bounds (y := fun j => y j + 3 / 2) le_rfl 0).2,
    (pi_norm_lt_iff two_pos).2 fun j => abs_lt.2 (by have := coord_bounds hy j; constructor <;> linarith)⟩

/-- Surgery on the spheres and then on their meridians gives back the space that we started with. -/
theorem FramedAt.cancel (h : FramedAt N S 3) (hN : IsSemilinear N) :
    IsFramed (N \ core S) (meridians S) ∧ ∃ φ, DoubleSurgery N S (meridians S) N ∅ φ := by
  obtain ⟨P, T, φ, glue, follows⟩ := h.exists_gluing hN
  obtain ⟨ψ, back, left, -⟩ := glue.symm
  -- push the new circles aside
  obtain ⟨k, hk, translates⟩ := exists_translating_move (q := 3)
  obtain ⟨g, hg, inside, -⟩ := glue.target.exists_move_fibres (glue.target.isSemilinear_iff.2 glue.equiv.target) hk
    (by norm_num)
  have mem {b : R 2 × R 3} (hb : b ∈ tube (1 / 8)) : (b.1, fun j => b.2 j + 3 / 2) ∈ overlap :=
    ⟨hb.1, le_trans (by norm_num) (norm_shifted hb.2.le).1.le, (norm_shifted hb.2.le).2.le⟩
  have pushed (i) {b} (hb : b ∈ tube (1 / 8)) : g (T i b) = T i (b.1, fun j => b.2 j + 3 / 2) := by
    rw [inside i b (tube_mono (by norm_num) hb), translates _ hb.2.le]
  have clear (i) {b} (hb : b ∈ tube (1 / 8)) : meridians S i b ∈ N \ region S (closedTube (5 / 4)) :=
    have inTube := overlap_subset (exchange_mem (mem hb))
    ⟨(h.emb i).mapsTo inTube, fun bad => ((h.embs.mem_region_iff (closedTube_subset_tube (by norm_num)) inTube).1 bad).2.not_gt
      ((norm_shifted hb.2.le).1.trans_eq (norm_exchange (mem hb)).symm)⟩
  have eighth : (0 : ℝ) < 1 / 8 := by norm_num
  have clearCore : core (meridians S) ⊆ N \ region S (closedTube (5 / 4)) := by
    rintro _ ⟨i, x, hx, rfl⟩; exact clear i (mem_tube_zero hx eighth)
  -- they now lie in the part that comes from `N`, where they are the meridians
  have framed : IsFramed N (meridians S) := by
    have small := closedTube_subset_tube (p := 2) (q := 3) one_lt_two
    refine ((IsFramed.restrict ⟨2, glue.target.map hg.1⟩
      (.diff (glue.target.embs.isCompact_region small isCompact_closedTube).isClosed) ?_).map back.isPLEmb).congr
      ⟨1 / 8, eighth, fun i b hb => ?_⟩ fun i => by semilinear
    · rintro _ ⟨i, x, hx, rfl⟩
      have hb := mem_tube_zero (q := 3) hx eighth
      have inTube : (x, fun j => (0 : R 3) j + 3 / 2) ∈ tube 2 := ⟨hx, (norm_shifted hb.2.le).2⟩
      simp only [Function.comp, pushed i hb]
      exact ⟨(glue.target.emb i).mapsTo inTube, fun bad => ((glue.target.embs.mem_region_iff small inTube).1 bad).2.not_gt
        (lt_trans (by norm_num) (norm_shifted hb.2.le).1)⟩
    · simp only [Function.comp, pushed i hb, follows i _ (mem hb)]
      exact left _ (diff_subset_exterior (clear i hb))
  obtain ⟨ψ', undo, -⟩ := (glue.map hg).symm
  exact ⟨framed.restrict (.diff (IsFramed.isCompact_core ⟨3, h⟩).isClosed)
      (clearCore.trans (diff_subset_exterior.trans exterior_subset)),
    _, framed, P, φ, ψ', ⟨S, T, .refl S, glue, by rwa [empty_union]⟩,
    ⟨_, S, ⟨1 / 8, eighth, fun i b hb => ((pushed i hb).trans (follows i _ (mem hb))).symm⟩, undo, by simp⟩, rfl⟩

omit [Finite ι] in
/-- The circles `meridians S i` are homotopic to the small circles around the spheres. -/
theorem FramedAt.readsCore_meridians (h : FramedAt N S 3) {X : Set E} (sub : N \ core S ⊆ X) {m : Holonomy X G} {i : ι}
    {g : G} (reads : m.ReadsMeridian (S i) g) : m.ReadsCore (meridians S i) g := by
  let y : R 3 := fun j => (0 : R 3) j + 3 / 2
  have hy : ‖y‖ ∈ Ioo (5 / 4 : ℝ) 2 := norm_shifted (by simp)
  have base : ‖collarBase y‖ = 1 := norm_collarBase ⟨by linarith [hy.1], hy.2.le⟩
  have punctured : IsMap (S i) {a | a ∈ tube 3 ∧ a.2 ≠ 0} X := ⟨(h.emb i).continuousOn.mono fun _ ha => ha.1,
    fun a ha => sub ⟨(h.emb i).mapsTo ha.1, mt (h.mem_core_iff ha.1).1 ha.2⟩⟩
  obtain ⟨r, pos, reads⟩ := reads
  obtain ⟨ε, ε₀, εr, ε₁⟩ : ∃ ε, 0 < ε ∧ ε < r ∧ ε < 1 := ⟨min r 1 / 2, by grind⟩
  have slide {K : ℝ × R 2 → R 2} (hK : Continuous K) (norm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 → ‖K (s, u)‖ ∈ Ioo (0 : ℝ) 3) :=
    have maps : MapsTo (fun a => (collarBase y, K a)) (Icc 0 1 ×ˢ {u | ‖u‖ = 1}) {a | a ∈ tube 3 ∧ a.2 ≠ 0} :=
      fun a ha => ⟨⟨base, (norm _ ha.1 _ ha.2).2⟩, norm_pos_iff.1 (norm _ ha.1 _ ha.2).1⟩
    Holonomy.Reads.homotopy (m := m) (g := g) (K := fun a => S i (collarBase y, K a))
      ⟨punctured.continuousOn.comp (by fun_prop) maps, punctured.mapsTo.comp maps⟩
  -- enlarge a small circle to the unit circle, and then move it out along the collar
  have unit := slide (K := fun a => max ε a.1 • a.2) (by fun_prop)
    (fun s hs u hu => by rw [norm_smul_unit (le_max_of_le_left ε₀.le) hu]; grind)
    (by simpa [ε₀.le] using reads _ base ε ε₀ εr)
  have := slide (K := fun a => collar a.2 (min (1 + a.1) ‖y‖)) (by fun_prop)
    (fun s hs u hu => by rw [norm_collar hu (by grind)]; grind)
    (by simpa [ε₁.le, show 1 ≤ ‖y‖ by linarith [hy.1], collar_one] using unit)
  dsimp only at this
  rwa [min_eq_right (by linarith [hy.2])] at this

/-- **Cancelling a block** (compare Lemma 7.1). Let spheres lie in a chart `χ : N → P`. They have framed meridians in the
same chart, such that surgery on the spheres and on the meridians leaves `P` as it was. -/
theorem IsFramed.exists_cancelling_meridians {P : Set F} {χ : E → F} {X : Set E} {m : Holonomy X G} {μ : ι → G}
    (h : IsFramed N S) (hN : IsSemilinear N) (hχ : IsPLEmb χ N P) (hP : IsSemilinear P) (sub : N \ core S ⊆ X)
    (reads : ∀ i, m.ReadsMeridian (S i) (μ i)) :
    ∃ T, IsFramed (N \ core S) T ∧ (∀ i, m.ReadsCore (T i) (μ i)) ∧
      ∃ φ, DoubleSurgery P (fun i => χ ∘ S i) (fun i => χ ∘ T i) P ∅ φ := by
  obtain ⟨S₁, same, wide⟩ := h.exists_framedAt
  rw [same.core_eq] at sub ⊢
  obtain ⟨-, _, framed, Q, φ₁, φ₂, ⟨S₂, T, same', first⟩, second, rfl⟩ := (wide.map hχ).cancel hP
  exact ⟨meridians S₁, (wide.cancel hN).1, fun i => wide.readsCore_meridians sub ((reads i).congr same),
    _, framed, Q, φ₁, φ₂, ⟨S₂, T, (same.map χ).trans same', first⟩, second, rfl⟩

end FourSphere
