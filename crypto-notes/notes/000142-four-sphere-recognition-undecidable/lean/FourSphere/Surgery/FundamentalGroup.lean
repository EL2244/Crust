import FourSphere.Surgery.Defs
import FourSphere.Homotopy

/-!
# What surgery does to the fundamental group

The complement of the old spheres is homeomorphic to the complement of the new ones. Removing a circle from a 4-manifold
does not change the fundamental group, and putting a 2-sphere back kills its meridian.
-/
noncomputable section

namespace FourSphere

open Set

variable {ι E F G H : Type} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [Group G] [Group H] {p q : ℕ} {N C D : Set E} {P : Set F} {φ : E → F}

/-- A tube without its core is a product of two spheres and an interval. This map exchanges the two spheres. -/
def radialExchange (a : R p × R q) : R q × R p := (‖a.2‖⁻¹ • a.2, ‖a.2‖ • a.1)

theorem norm_smul_unit {ε : ℝ} {y : R q} (pos : 0 ≤ ε) (hy : ‖y‖ = 1) : ‖ε • y‖ = ε := by
  rw [norm_smul_of_nonneg pos, hy, mul_one]

theorem radialExchange_smul {ε : ℝ} (x : R p) {y : R q} (pos : 0 < ε) (hy : ‖y‖ = 1) :
    radialExchange (x, ε • y) = (y, ε • x) := by
  simp only [radialExchange, norm_smul_unit pos.le hy, inv_smul_smul₀ pos.ne']

section
variable {S : ι → R p × R q → E} {T : ι → R q × R p → F}

omit [Finite ι] in
theorem FramedAt.mem_core_iff {r : ℝ} (h : FramedAt N S r) {i : ι} {a : R p × R q} (ha : a ∈ tube r) :
    S i a ∈ core S ↔ a.2 = 0 :=
  ⟨fun ⟨_, _, hx, e⟩ => (h.embs.eq_of_eq (mem_tube_zero hx h.pos) ha e).2 ▸ rfl,
    fun zero => ⟨i, a.1, ha.1, by rw [← zero]⟩⟩

omit [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] in
theorem exterior_subset : exterior N S ⊆ N \ core S :=
  fun _ hz => ⟨hz.1, fun ⟨i, _, hx, e⟩ => hz.2 ⟨i, _, mem_tube_zero hx one_pos, e⟩⟩

/-- The homeomorphism from the complement of the spheres `S i` to the complement of the spheres `T i`. -/
def complementMap (S : ι → R p × R q → E) (T : ι → R q × R p → F) (φ : E → F) : E → F :=
  patch S (tube 1) (fun i => T i ∘ radialExchange) φ

omit [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] in
theorem complementMap_eq {z : E} (hz : z ∈ exterior N S) : complementMap S T φ z = φ z := patch_of_notMem hz.2

namespace Gluing

omit [Finite ι] in
theorem complementMap_apply (h : Gluing N S P T φ) (i : ι) {ε : ℝ} {x : R p} {y : R q} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : complementMap S T φ (S i (x, ε • y)) = T i (y, ε • x) := by
  rw [complementMap, h.source.embs.patch_apply (tube_mono one_le_two)
    (show (x, ε • y) ∈ tube 1 from ⟨hx, (norm_smul_unit hε.1.le hy).trans_lt hε.2⟩), Function.comp,
    radialExchange_smul x hε.1 hy]

theorem continuousOn_complementMap (h : Gluing N S P T φ) : ContinuousOn (complementMap S T φ) (N \ core S) := by
  have small := closedTube_subset_tube (p := p) (q := q) one_lt_two
  refine h.source.embs.continuousOn_patch (isOpenIn_tube one_le_two) tube_subset_closedTube small isCompact_closedTube
    (fun _ hz => hz.1) (fun i => ?_) (h.equiv.continuousOn.mono fun _ hz => ⟨hz.1.1, hz.2⟩) fun i a ha => ?_
  · have ne {a} (ha : a ∈ closedTube 1 ∩ S i ⁻¹' (N \ core S)) : ‖a.2‖ ≠ 0 :=
      norm_ne_zero_iff.2 (mt (h.source.mem_core_iff (small ha.1)).2 ha.2.2)
    refine (h.target.emb i).continuousOn.comp (fun a ha => ContinuousAt.continuousWithinAt ?_) fun a ha =>
      ⟨by simp [radialExchange, norm_smul, ne ha], (norm_smul_unit (norm_nonneg _) ha.1.1).trans_lt (small ha.1).2⟩
    have := ne ha
    unfold radialExchange
    fun_prop (disch := assumption)
  · have one : ‖a.2‖ = 1 := le_antisymm ha.1.2 (not_lt.1 fun lt => ha.2 ⟨ha.1.1, lt⟩)
    simpa [radialExchange, one] using h.seam i a.1 a.2 ha.1.1 one

omit [Finite ι] in
theorem complementMap_inverse {ψ : F → E} (h : Gluing N S P T φ) (back : Gluing P T N S ψ)
    (left : ∀ z ∈ exterior N S, ψ (φ z) = z) {z : E} (hz : z ∈ N \ core S) :
    complementMap S T φ z ∈ P \ core T ∧ complementMap T S ψ (complementMap S T φ z) = z := by
  by_cases mem : z ∈ region S (tube 1)
  · obtain ⟨i, ⟨x, y⟩, ha, rfl⟩ := mem
    have pos : 0 < ‖y‖ := norm_pos_iff.2 (mt (h.source.mem_core_iff (tube_mono one_le_two ha)).2 hz.2)
    obtain ⟨ε, y, hε, hy, rfl⟩ : ∃ ε y', ε ∈ Ioo (0 : ℝ) 1 ∧ ‖y'‖ = 1 ∧ ε • y' = y :=
      ⟨‖y‖, ‖y‖⁻¹ • y, ⟨pos, ha.2⟩, by simp [norm_smul, pos.ne'], smul_inv_smul₀ pos.ne' y⟩
    have norm : ‖ε • x‖ = ε := norm_smul_unit hε.1.le ha.1
    have mem : (y, ε • x) ∈ tube 2 := ⟨hy, norm.trans_lt (hε.2.trans one_lt_two)⟩
    rw [h.complementMap_apply i hε ha.1 hy]
    exact ⟨⟨(h.target.emb i).mapsTo mem, mt (h.target.mem_core_iff mem).1 (norm_pos_iff.1 (hε.1.trans_eq norm.symm))⟩,
      back.complementMap_apply i hε hy ha.1⟩
  · have mem' := h.equiv.mapsTo ⟨hz.1, mem⟩
    rw [complementMap, complementMap, patch_of_notMem mem, patch_of_notMem mem'.2]
    exact ⟨exterior_subset mem', left z ⟨hz.1, mem⟩⟩

/-- The two complements have the same fundamental group, even after a further set `D` is removed. -/
theorem exists_marking (h : Gluing N S P T φ) (sub : D ⊆ exterior N S) (m : Marking ((N \ D) \ core S) G) :
    ∃ m' : Marking ((P \ φ '' D) \ core T) G, ∀ γ g, m.Reads γ g → m'.Reads (complementMap S T φ ∘ γ) g := by
  obtain ⟨ψ, back, left, right⟩ := h.symm
  have there {z} := h.complementMap_inverse back left (z := z)
  have again {z} := back.complementMap_inverse h right (z := z)
  have emb : IsOpenEmb (complementMap S T φ) (N \ core S) (P \ core T) :=
    .of_inverse h.continuousOn_complementMap back.continuousOn_complementMap (fun _ hz => (there hz).1)
      (fun _ hz => (again hz).1) (fun _ hz => (there hz).2) (fun _ hz => (again hz).2) (.refl _)
  have image : complementMap S T φ '' D = φ '' D := EqOn.image_eq fun _ hz => complementMap_eq (sub hz)
  have emb := emb.diff (sub.trans exterior_subset)
  rw [image, sdiff_right_comm N, sdiff_right_comm P] at emb
  refine m.exists_image emb (Subset.antisymm emb.isOpenIn_image.subset fun w hw => ?_)
  obtain ⟨mem, eq⟩ := again ⟨hw.1.1, hw.2⟩
  exact ⟨_, ⟨⟨mem.1, fun bad => hw.1.2 (image.subset ⟨_, bad, eq⟩)⟩, mem.2⟩, eq⟩

end Gluing

omit [Finite ι] in
theorem FramedAt.diff (h : FramedAt N S 2) (sub : D ⊆ exterior N S) : FramedAt (N \ D) S 1 :=
  (h.mono one_pos one_le_two).codRestrict (fun _ hz => hz.1) fun i _ ha =>
    ⟨(h.emb i).mapsTo (tube_mono one_le_two ha), fun mem => (sub mem).2 (mem_region i ha)⟩

end

theorem Holonomy.ReadsCore.congr {ι E : Type} [NormedAddCommGroup E] {X : Set E} {m : Holonomy X G}
    {T T' : ι → R 2 × R q → E} {i : ι} {g : G} (h : m.ReadsCore (T i) g) (same : SameGerm T T') :
    m.ReadsCore (T' i) g := by
  obtain ⟨r, pos, eq⟩ := same
  simpa only [ReadsCore, eq i (mem_tube_zero (norm_circle _) pos)] using h

theorem Holonomy.ReadsMeridian.congr {ι E : Type} [NormedAddCommGroup E] {X : Set E} {m : Holonomy X G}
    {S S' : ι → R p × R 2 → E} {i : ι} {g : G} (h : m.ReadsMeridian (S i) g) (same : SameGerm S S') :
    m.ReadsMeridian (S' i) g := by
  obtain ⟨r, pos, eq⟩ := same
  obtain ⟨s, pos', reads⟩ := h
  refine ⟨min r s, lt_min pos pos', fun x hx ε ε₀ lt => ?_⟩
  have mem (t) : (x, ε • circle t) ∈ tube r := ⟨hx, (norm_smul_unit ε₀.le (norm_circle t)).trans_lt (lt_min_iff.1 lt).1⟩
  simpa only [eq i (mem _)] using reads x hx ε ε₀ (lt_min_iff.1 lt).2

/-- **Surgery on 2-spheres** gives a space with the fundamental group of their complement. -/
theorem Surgery.exists_marking_of_spheres {S : ι → R 3 × R 2 → E} (h : Surgery N S P C φ) (sub : D ⊆ C)
    (m : Marking ((N \ D) \ core S) G) :
    ∃ m' : Marking (P \ φ '' D) G, ∀ γ g, (∀ t, γ t ∈ C) → m.Reads γ g → m'.Reads (φ ∘ γ) g := by
  obtain ⟨S₁, T, same, glue, clear⟩ := h
  have clear := clear.trans diff_subset_exterior
  revert m
  rw [same.core_eq]
  intro m
  obtain ⟨m₁, reads₁⟩ := glue.exists_marking (sub.trans clear) m
  obtain ⟨m₂, reads₂⟩ := m₁.exists_fill_circles
    ⟨1, glue.target.diff (by rintro _ ⟨z, hz, rfl⟩; exact glue.equiv.mapsTo (clear (sub hz)))⟩
  refine ⟨m₂, fun γ g mem reads => ?_⟩
  rw [show φ ∘ γ = complementMap S₁ T φ ∘ γ from funext fun t => (complementMap_eq (clear (mem t))).symm]
  exact reads₂ _ _ (reads₁ _ _ reads)

/-- **Surgery on circles** adds their classes as relators. -/
theorem Surgery.exists_marking_of_circles {T : ι → R 2 × R 3 → E} (h : Surgery N T P C φ) (sub : D ⊆ C)
    (m : Marking (N \ D) G) {c : ι → G} (cores : ∀ i, m.ReadsCore (T i) (c i)) {f : G →* H}
    (quot : IsQuotientBy f (range c)) :
    ∃ m' : Marking (P \ φ '' D) H, ∀ γ g, (∀ t, γ t ∈ C) → m.Reads γ g → m'.Reads (φ ∘ γ) (f g) := by
  obtain ⟨T₁, S, same, glue, clear⟩ := h
  have clear := clear.trans diff_subset_exterior
  have old := glue.source.diff (sub.trans clear)
  have new := glue.target.diff (D := φ '' D) (by rintro _ ⟨z, hz, rfl⟩; exact glue.equiv.mapsTo (clear (sub hz)))
  obtain ⟨m₀, reads₀⟩ := m.exists_diff_circles ⟨1, old⟩
  obtain ⟨m₁, reads₁⟩ := glue.exists_marking (sub.trans clear) m₀
  -- the meridian of a new sphere is a parallel copy of the old circle
  have meridian (i) : m₁.ReadsMeridian (S i) (c i) := by
    obtain ⟨y, hy⟩ : ∃ y : R 3, ‖y‖ = 1 := ⟨fun _ => 1, by simp⟩
    have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have mem {s : ℝ} {x : R 2} (hs : s ∈ Icc (0 : ℝ) 1) (hx : ‖x‖ = 1) : (x, (s / 2) • y) ∈ tube 1 :=
      ⟨hx, (norm_smul_unit (by linarith [hs.1]) hy).trans_lt (by linarith [hs.2])⟩
    have parallel := Holonomy.Reads.homotopy (K := fun a => T₁ i (a.2, (a.1 / 2) • y))
      ⟨(old.emb i).continuousOn.comp (by fun_prop) fun a ha => mem ha.1 ha.2,
        fun a ha => (old.emb i).mapsTo (mem ha.1 ha.2)⟩
      (by simpa [Holonomy.ReadsCore] using (cores i).congr same)
    have := reads₁ _ _ ((reads₀ _ _).2 ⟨parallel, fun t => mt (old.mem_core_iff (mem ⟨zero_le_one, le_rfl⟩ (norm_circle t))).1
      (norm_pos_iff.1 (half.1.trans_eq (norm_smul_unit half.1.le hy).symm))⟩)
    simp only [Function.comp_def, glue.complementMap_apply i half (norm_circle _) hy] at this
    exact Holonomy.readsMeridian_of_reads ⟨(new.emb i).continuousOn.mono fun _ ha => ha.1,
      fun a ha => ⟨(new.emb i).mapsTo ha.1, mt (new.mem_core_iff ha.1).1 ha.2⟩⟩ hy half.1 half.2 this
  obtain ⟨m₂, reads₂⟩ := m₁.exists_fill_spheres ⟨1, new⟩ meridian quot
  refine ⟨m₂, fun γ g mem reads => ?_⟩
  rw [show φ ∘ γ = complementMap T₁ S φ ∘ γ from funext fun t => (complementMap_eq (clear (mem t))).symm]
  exact reads₂ _ _ (reads₁ _ _ ((reads₀ _ _).2 ⟨reads, fun t => (exterior_subset (clear (mem t))).2⟩))

end FourSphere
