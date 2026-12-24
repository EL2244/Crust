import FourSphere.Tubes.Fibres

/-!
# Surgery, and the uniqueness of its result

Surgery on a framed sphere removes a tube `Sᵖ⁻¹ × Dᵠ` around it and glues in `Dᵖ × Sᵠ⁻¹`, which has the same boundary. We
treat it as a relation between the spaces before and after. The result depends only on the germ of the framing, because
any two tubes with the same germ can be shrunk until they coincide.
-/
namespace FourSphere

open Set

variable {ι E E' F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Coords E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Coords F'] {p q : ℕ}

/-- What is left of `N` when the open tubes of radius 1 are removed. -/
def exterior (N : Set E) (S : ι → R p × R q → E) : Set E := N \ region S (tube 1)

/-- The space `P` is `N` with the tubes `S i` replaced by the tubes `T i`. The map `φ` identifies what is left of the two. -/
structure Gluing (N : Set E) (S : ι → R p × R q → E) (P : Set F) (T : ι → R q × R p → F) (φ : E → F) : Prop where
  source : FramedAt N S 2
  target : FramedAt P T 2
  equiv : IsPLEquiv φ (exterior N S) (exterior P T)
  seam : ∀ i x y, ‖x‖ = 1 → ‖y‖ = 1 → φ (S i (x, y)) = T i (y, x)

/-- **Surgery** on the framed spheres `S i` turns `N` into `P`. It stays clear of the set `C`, which `φ` carries into `P`. -/
def Surgery (N : Set E) (S : ι → R p × R q → E) (P : Set F) (C : Set E) (φ : E → F) : Prop :=
  ∃ S₁ T, SameGerm S S₁ ∧ Gluing N S₁ P T φ ∧ C ⊆ N \ region S₁ (closedTube (5 / 4))

variable {N C D : Set E} {N' C' : Set E'} {P : Set F} {P' : Set F'} {S : ι → R p × R q → E} {S' : ι → R p × R q → E'}
  {T : ι → R q × R p → F} {φ : E → F} {φ' : E' → F'}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] in
theorem diff_subset_exterior : N \ region S (closedTube (5 / 4)) ⊆ exterior N S :=
  fun _ hz => ⟨hz.1, fun mem => hz.2 (region_mono ((tube_mono (by norm_num)).trans tube_subset_closedTube) mem)⟩

theorem FramedAt.mem_exterior_iff (h : FramedAt N S 2) {i : ι} {a : R p × R q} (ha : a ∈ tube 2) :
    S i a ∈ exterior N S ↔ 1 ≤ ‖a.2‖ := by
  rw [exterior, mem_sdiff, h.embs.mem_region_iff (tube_mono one_le_two) ha]
  simp [(h.emb i).mapsTo ha, tube, ha.1]

theorem FramedAt.seam_mem (h : FramedAt N S 2) (i : ι) {x : R p} {y : R q} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    S i (x, y) ∈ exterior N S := (h.mem_exterior_iff ⟨hx, hy.trans_lt one_lt_two⟩).2 hy.ge

variable [Finite ι]

theorem FramedAt.isSemilinear_iff (h : FramedAt N S 2) : IsSemilinear N ↔ IsSemilinear (exterior N S) := by
  refine ⟨fun _ => by semilinear, fun _ => ?_⟩
  rw [show N = exterior N S ∪ region S (tube 1) from Set.ext fun z => by
    have (mem : z ∈ region S (tube 1)) := h.embs.region_subset (tube_mono one_le_two) mem
    simp only [exterior, mem_union, mem_sdiff]; tauto]
  semilinear

/-- A homeomorphism that matches the tubes restricts to their exteriors. -/
theorem IsPLEquiv.exterior {h : E → E'} (hh : IsPLEquiv h N N') (hS : FramedAt N S 2)
    (eq : ∀ i, ∀ a ∈ tube 1, h (S i a) = S' i a) : IsPLEquiv h (exterior N S) (exterior N' S') := by
  have image : h '' FourSphere.exterior N S = FourSphere.exterior N' S' := by
    have mem (i) (a) (ha : a ∈ tube 1) := (hS.emb i).mapsTo (tube_mono one_le_two ha)
    have inj : ∀ x ∈ N, ∀ y ∈ N, h x = h y → x = y := hh.injOn
    rw [← hh.image_eq]
    ext z
    simp only [FourSphere.exterior, region, mem_image, mem_sdiff, mem_ofPred_eq]
    grind
  exact image ▸ hh.subset (fun _ hz => hz.1) (hS.isSemilinear_iff.1 hh.source)

/-- Conversely, a homeomorphism of the exteriors that matches their boundaries extends over the tubes. -/
theorem IsPLEquiv.exists_filling {e : E → E'} (he : IsPLEquiv e (FourSphere.exterior N S) (FourSphere.exterior N' S'))
    (hS : FramedAt N S 2) (hS' : FramedAt N' S' 2) (seam : ∀ i x y, ‖x‖ = 1 → ‖y‖ = 1 → e (S i (x, y)) = S' i (x, y)) :
    ∃ g, IsPLEquiv g N N' ∧ EqOn g e (FourSphere.exterior N S) := by
  obtain ⟨e', he', left, right⟩ := he.symm
  have sub : (tube 1 : Set (R p × R q)) ⊆ tube 2 := tube_mono one_le_two
  have half {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [Coords E'] {N N'} {S : ι → R p × R q → E} {S' : ι → R p × R q → E'} {e e'} (hS : FramedAt N S 2)
      (hS' : FramedAt N' S' 2) (he : IsPLEquiv e (FourSphere.exterior N S) (FourSphere.exterior N' S'))
      (left : ∀ z ∈ FourSphere.exterior N S, e' (e z) = z)
      (seam : ∀ i x y, ‖x‖ = 1 → ‖y‖ = 1 → e (S i (x, y)) = S' i (x, y)) : ContinuousOn (patch S (tube 1) S' e) N ∧
      ∀ z ∈ N, patch S (tube 1) S' e z ∈ N' ∧ patch S' (tube 1) S e' (patch S (tube 1) S' e z) = z := by
    refine ⟨hS.embs.continuousOn_patch (isOpenIn_tube one_le_two) tube_subset_closedTube
      (closedTube_subset_tube one_lt_two) isCompact_closedTube Subset.rfl
      (fun i => (hS'.emb i).continuousOn.mono fun a ha => closedTube_subset_tube one_lt_two ha.1) he.continuousOn
      fun i a ha => seam i a.1 a.2 ha.1.1 (le_antisymm ha.1.2 (not_lt.1 fun lt => ha.2 ⟨ha.1.1, lt⟩)), fun z hz => ?_⟩
    by_cases mem : z ∈ region S (tube 1)
    · obtain ⟨i, a, ha, rfl⟩ := mem
      rw [hS.embs.patch_apply sub ha]
      exact ⟨(hS'.emb i).mapsTo (sub ha), hS'.embs.patch_apply sub ha⟩
    · have mem' := he.mapsTo ⟨hz, mem⟩
      rw [patch_of_notMem mem, patch_of_notMem mem'.2]
      exact ⟨mem'.1, left z ⟨hz, mem⟩⟩
  obtain ⟨cg, there⟩ := half hS hS' he left seam
  obtain ⟨cg', back⟩ := half hS' hS he' right fun i x y hx hy => by rw [← seam i x y hx hy, left _ (hS.seam_mem i hx hy)]
  exact ⟨_, .of_inverse (hS.isSemilinear_iff.2 he.source) (hS.embs.isSemilinearMap_patch sub (by semilinear)
    (fun i => (hS'.emb i).isSemilinear) he.isSemilinear) cg cg' (fun z hz => (there z hz).1) (fun z hz => (back z hz).1)
    (fun z hz => (there z hz).2) fun z hz => (back z hz).2, fun z hz => patch_of_notMem hz.2⟩

namespace Gluing

/-- Surgery can be undone. -/
theorem symm (h : Gluing N S P T φ) :
    ∃ ψ, Gluing P T N S ψ ∧ (∀ z ∈ exterior N S, ψ (φ z) = z) ∧ ∀ z ∈ exterior P T, φ (ψ z) = z := by
  obtain ⟨ψ, hψ, left, right⟩ := h.equiv.symm
  exact ⟨ψ, ⟨h.target, h.source, hψ, fun i y x hy hx => by rw [← h.seam i x y hx hy, left _ (h.source.seam_mem i hx hy)]⟩,
    left, right⟩

theorem map {g : F → F'} (h : Gluing N S P T φ) (hg : IsPLEquiv g P P') : Gluing N S P' (fun i => g ∘ T i) (g ∘ φ) :=
  ⟨h.source, h.target.map hg.1, (hg.exterior h.target fun _ _ _ => rfl).comp h.equiv,
    fun i x y hx hy => congrArg g (h.seam i x y hx hy)⟩

/-- Away from the closed tubes, `φ` is an open embedding. -/
theorem isPLEmb (h : Gluing N S P T φ) : IsPLEmb φ (N \ region S (closedTube 1)) P := by
  have sub {E : Type} {p q : ℕ} {N : Set E} {S : ι → R p × R q → E} : N \ region S (closedTube 1) ⊆ exterior N S :=
    fun _ hz => ⟨hz.1, fun mem => hz.2 (region_mono tube_subset_closedTube mem)⟩
  have small {p q : ℕ} := closedTube_subset_tube (p := p) (q := q) one_lt_two
  have iff {z} (hz : z ∈ exterior N S) : φ z ∈ region T (closedTube 1) ↔ z ∈ region S (closedTube 1) := by
    constructor
    · rintro ⟨i, ⟨y, x⟩, ha, e⟩
      have hx := le_antisymm ha.2 ((h.target.mem_exterior_iff (small ha)).1 (e ▸ h.equiv.mapsTo hz))
      exact ⟨i, (x, y), ⟨hx, ha.1.le⟩, h.equiv.injOn (h.source.seam_mem i hx ha.1) hz ((h.seam i x y hx ha.1).trans e)⟩
    · rintro ⟨i, ⟨x, y⟩, ha, rfl⟩
      have hy := le_antisymm ha.2 ((h.source.mem_exterior_iff (small ha)).1 hz)
      exact ⟨i, (y, x), ⟨hy, ha.1.le⟩, (h.seam i x y ha.1 hy).symm⟩
  exact ⟨(h.equiv.restrictPreimage sub fun z => ⟨fun hz => ⟨sub hz, (h.equiv.mapsTo (sub hz)).1, mt (iff (sub hz)).1 hz.2⟩,
    fun hz => ⟨hz.1.1, mt (iff hz.1).2 hz.2.2⟩⟩).enlarge
      (.diff (h.target.embs.isCompact_region small isCompact_closedTube).isClosed), h.equiv.isSemilinear⟩

end Gluing

namespace Surgery

omit [Finite ι] in
theorem mono (h : Surgery N S P C φ) (sub : D ⊆ C) : Surgery N S P D φ :=
  let ⟨S₁, T, same, glue, clear⟩ := h
  ⟨S₁, T, same, glue, sub.trans clear⟩

omit [Finite ι] in
theorem subset (h : Surgery N S P C φ) : C ⊆ N := let ⟨_, _, _, _, clear⟩ := h; fun _ hz => (clear hz).1

theorem map {g : F → F'} (h : Surgery N S P C φ) (hg : IsPLEquiv g P P') : Surgery N S P' C (g ∘ φ) :=
  let ⟨S₁, _, same, glue, clear⟩ := h
  ⟨S₁, _, same, glue.map hg, clear⟩

theorem isSemilinear (h : Surgery N S P C φ) : IsSemilinear P :=
  let ⟨_, _, _, glue, _⟩ := h
  glue.target.isSemilinear_iff.2 glue.equiv.target

/-- A surgery that stays clear of `C` stays clear of a neighbourhood of `C`, and embeds it in the result. -/
theorem exists_nhds (h : Surgery N S P C φ) : ∃ V, C ⊆ V ∧ IsOpenIn V N ∧ Surgery N S P V φ ∧ IsPLEmb φ V P := by
  obtain ⟨S₁, T, same, glue, clear⟩ := h
  have isOpen : IsOpenIn (N \ region S₁ (closedTube (5 / 4))) N :=
    .diff (glue.source.embs.isCompact_region (closedTube_subset_tube (by norm_num)) isCompact_closedTube).isClosed
  have sub : N \ region S₁ (closedTube (5 / 4)) ⊆ N \ region S₁ (closedTube 1) :=
    fun z hz => ⟨hz.1, fun mem => hz.2 (region_mono ((closedTube_subset_tube (by norm_num)).trans tube_subset_closedTube) mem)⟩
  exact ⟨_, clear, isOpen, ⟨S₁, T, same, glue, Subset.rfl⟩,
    glue.isPLEmb.restrict (inter_eq_left.2 sub ▸ isOpen.restrict fun _ hz => hz.1)⟩

/-- **Uniqueness.** If a PL homeomorphism matches two families of framed spheres, then the results of surgery on them are
PL homeomorphic. -/
theorem unique {h : E → E'} (s : Surgery N S P C φ) (s' : Surgery N' S' P' C' φ') (hh : IsPLEquiv h N N')
    (same : SameGerm (fun i => h ∘ S i) S') : ∃ g, IsPLEquiv g P P' ∧ ∀ z ∈ C, h z ∈ C' → g (φ z) = φ' (h z) := by
  obtain ⟨S₁, T, same₁, glue, clear⟩ := s
  obtain ⟨S₁', T', same₁', glue', clear'⟩ := s'
  -- shrink both tubes into the zone in which they agree
  obtain ⟨r, pos, agree⟩ := ((same₁.symm.map h).trans same).trans same₁'
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one pos (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨k, hk, shrinks⟩ := exists_shrinking_move (q := q) n
  obtain ⟨f, hf, inside, outside⟩ := glue.source.exists_move_fibres hh.source hk (by norm_num)
  obtain ⟨f', hf', inside', outside'⟩ := glue'.source.exists_move_fibres hh.target hk (by norm_num)
  obtain ⟨b, hb, undo, -⟩ := hf'.symm
  have matched (i) (a) (ha : a ∈ closedTube 1) : b (h (f (S₁ i a))) = S₁' i a := by
    have mem := closedTube_subset_tube one_lt_two ha
    rw [← undo _ ((glue'.source.emb i).mapsTo mem), inside i a mem, inside' i a mem, shrinks _ ha.2]
    exact congrArg b (agree i (x := (a.1, _)) ⟨ha.1, (norm_half_pow_smul n _).trans_lt
      ((mul_le_of_le_one_right (by positivity) ha.2).trans_lt small)⟩)
  -- so the two results have the same exterior, and the same tubes are glued to it
  obtain ⟨ψ, back, left, -⟩ := glue.symm
  have middle := (hb.comp (hh.comp hf)).exterior glue.source fun i a ha => matched i a (tube_subset_closedTube ha)
  obtain ⟨g, hg, eq⟩ := (glue'.equiv.comp (middle.comp back.equiv)).exists_filling glue.target glue'.target
    fun i y x hy hx => by
      simp only [Function.comp]
      rw [back.seam i y x hy hx, matched i _ ⟨hx, hy.le⟩, glue'.seam i x y hx hy]
  refine ⟨g, hg, fun z hz hz' => ?_⟩
  have mem : z ∈ exterior N S₁ := diff_subset_exterior (clear hz)
  have fixed : b (h z) = h z := by simpa only [outside' _ (clear' hz').2] using undo _ (clear' hz').1
  simp only [eq (glue.equiv.mapsTo mem), Function.comp, left z mem, outside z (clear hz).2, fixed]

end Surgery

end FourSphere
