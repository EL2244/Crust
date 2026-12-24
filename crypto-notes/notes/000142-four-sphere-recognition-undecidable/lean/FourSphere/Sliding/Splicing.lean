import FourSphere.Sliding.Avoidance

/-!
# Moving one half of a framed circle

Two opposite corners, the *joints*, cut each circle into an outward and a homeward half. Apply a homeomorphism `k`,
which is the identity near the joints, to the outward halves alone. If they still miss the other halves, we have new
framed circles. If moreover `k` is a slide, then a homeomorphism takes the old circles to the new.
-/
namespace FourSphere.Sliding

open Set Metric Equiv

variable {ι : Type} {Ω : Set (R 4)} {T : ι → R 2 × R 3 → R 4} {k : Perm (R 4)}

/-- An injection is an open embedding if it agrees with open embeddings on two open sets that cover its domain. -/
theorem isOpenEmb_of_cover {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {f f₁ f₂ : E → F} {A A₁ A₂ : Set E}
    {N : Set F} (h₁ : IsOpenEmb f₁ A N) (h₂ : IsOpenEmb f₂ A N) (open₁ : IsOpenIn A₁ A) (open₂ : IsOpenIn A₂ A)
    (cover : A ⊆ A₁ ∪ A₂) (eq₁ : EqOn f₁ f A₁) (eq₂ : EqOn f₂ f A₂) (inj : InjOn f A) : IsOpenEmb f A N := by
  refine ⟨continuousOn_iff'.2 fun V hV => ?_, inj, fun U hU => ?_⟩
  · have : f ⁻¹' V ∩ A = f₁ ⁻¹' V ∩ A ∩ A₁ ∪ f₂ ⁻¹' V ∩ A ∩ A₂ := by
      ext x
      have := @cover x; have := @eq₁ x; have := @eq₂ x
      simp only [mem_union, mem_inter_iff, mem_preimage] at *
      grind
    exact this ▸ (IsOpenIn.inter (continuousOn_iff'.1 h₁.continuousOn V hV) open₁).union
      (IsOpenIn.inter (continuousOn_iff'.1 h₂.continuousOn V hV) open₂)
  · have := (h₁.isOpenIn _ (hU.inter open₁)).union (h₂.isOpenIn _ (hU.inter open₂))
    rwa [(eq₁.mono inter_subset_right).image_eq, (eq₂.mono inter_subset_right).image_eq, ← image_union,
      ← inter_union_distrib_left, inter_eq_left.2 (hU.subset.trans cover)] at this

/-- The part of the circles over which the parameter lies in `D`. -/
def part (T : ι → R 2 × R 3 → R 4) (D : Set (R 2)) : Set (R 4) := {z | ∃ i, ∃ x ∈ D, ‖x‖ = 1 ∧ T i (x, 0) = z}

abbrev outward (T : ι → R 2 × R 3 → R 4) : Set (R 4) := part T {x | x 1 ≤ x 0}

abbrev homeward (T : ι → R 2 × R 3 → R 4) : Set (R 4) := part T {x | x 0 ≤ x 1}

abbrev joints (T : ι → R 2 × R 3 → R 4) : Set (R 4) := part T {x | x 0 = x 1}

/-- The circles with `k` applied to their outward halves. -/
noncomputable def splice (k : R 4 → R 4) (T : ι → R 2 × R 3 → R 4) (i : ι) (a : R 2 × R 3) : R 4 :=
  if a.1 1 ≤ a.1 0 then k (T i a) else T i a

theorem part_subset (framed : IsFramed Ω T) {D : Set (R 2)} : part T D ⊆ Ω :=
  fun _ ⟨i, x, _, h⟩ => framed.core_subset ⟨i, x, h⟩

/-- The two halves meet only at the joints. -/
theorem apart_halves (framed : IsFramed Ω T) (U : Set (R 4)) : Apart (U \ joints T) (outward T) (homeward T) := by
  obtain ⟨r, h⟩ := framed
  rintro _ mem ⟨i, x, hx, nx, rfl⟩ ⟨j, y, hy, ny, e⟩
  obtain rfl := h.disjoint _ _ _ (mem_tube_zero ny h.pos) _ (mem_tube_zero nx h.pos) e
  obtain ⟨⟩ := (h.emb j).injOn (mem_tube_zero ny h.pos) (mem_tube_zero nx h.pos) e
  exact mem.2 ⟨j, x, le_antisymm hy hx, nx, rfl⟩

theorem isCurve_square {D : Set (R 2)} (hD : IsClosed D) : IsCurve (sphere 0 1 ∩ D) := by
  refine ⟨(isCompact_sphere ..).inter_right hD,
    {(![1, 0], ![0, 1]), (![-1, 0], ![0, 1]), (![0, 1], ![1, 0]), (![0, -1], ![1, 0])}, toFinite _, fun x hx => ?_⟩
  have norm : ‖x‖ = 1 := by simpa using hx.1
  have le := (pi_norm_le_iff_of_nonneg zero_le_one).1 norm.le
  have ge := mt (pi_norm_lt_iff one_pos).2 norm.not_lt
  simp only [Fin.forall_fin_two, Real.norm_eq_abs, abs_le, abs_lt] at le ge
  have : x 0 = 1 ∨ x 0 = -1 ∨ x 1 = 1 ∨ x 1 = -1 := by grind
  simpa [funext_iff, Fin.forall_fin_two] using this

variable [Finite ι]

theorem isCurve_part (framed : IsFramed Ω T) {D : Set (R 2)} (hD : IsClosed D) : IsCurve (part T D) := by
  obtain ⟨r, h⟩ := framed
  convert IsCurve.iUnion fun i => (isCurve_square hD).image (f := fun x => T i (x, 0))
    (by have := (h.emb i).isSemilinear; semilinear)
    ((h.emb i).continuousOn.comp (by fun_prop) fun x hx => mem_tube_zero (by simpa using hx.1) h.pos) using 1
  ext z
  simp only [part, mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff, mem_sphere, dist_zero_right]
  grind

theorem isClosed_half (i j : Fin 2) : IsClosed {x : R 2 | x i ≤ x j} :=
  isClosed_le (continuous_apply i) (continuous_apply j)

/-- A neighbourhood of a closed part of the circles contains that part of a thin tube. -/
theorem exists_thin (framed : IsFramed Ω T) {D : Set (R 2)} (hD : IsClosed D) {N : Set (R 4)} (hN : IsOpen N)
    (sub : part T D ⊆ N) : ∃ r > 0, ∀ i, ∀ a ∈ tube r, a.1 ∈ D → T i a ∈ N := by
  obtain ⟨r, h⟩ := framed
  have (i : ι) : ∃ s > 0, ∀ a ∈ tube s, a.1 ∈ D → T i a ∈ N := by
    obtain ⟨V, hV, eq⟩ := continuousOn_iff'.1 (h.emb i).continuousOn N hN
    obtain ⟨s, pos, thin⟩ := exists_tube_subset (hV.union (hD.isOpen_compl.preimage continuous_fst)) fun x hx =>
      (em (x ∈ D)).imp_left fun mem => (eq.subset ⟨sub ⟨i, x, mem, hx, rfl⟩, mem_tube_zero hx h.pos⟩).1
    exact ⟨min s r, lt_min pos h.pos, fun a ha mem => (eq.symm.subset
      ⟨(thin (tube_mono (min_le_left ..) ha)).resolve_right (not_not.2 mem), tube_mono (min_le_right ..) ha⟩).1⟩
  choose s pos thin using this
  obtain ⟨t, pos, le⟩ := exists_pos_le pos
  exact ⟨t, pos, fun i a ha => thin i a (tube_mono (le i) ha)⟩

/-- If the circles miss each other after the move, so do thin tubes around them. -/
theorem exists_thin_apart (framed : IsFramed Ω T) (hk : IsMove (Ω \ joints T) k)
    (apart : Apart (Ω \ joints T) (k '' outward T) (homeward T)) :
    ∃ r > 0, ∀ i j, ∀ a ∈ tube r, ∀ b ∈ tube r, a.1 1 ≤ a.1 0 → b.1 0 ≤ b.1 1 → k (T i a) = T j b → T i a = T j b := by
  obtain ⟨C, compact, sub, hC⟩ := hk.exists_compact
  have home := isCurve_part framed (isClosed_half 0 1)
  obtain ⟨K, hK, inner, outer⟩ := exists_compact_between (compact.inter_right home.compact.isClosed)
    ((isCurve_part framed (isClosed_half 1 0)).move hk).compact.isClosed.isOpen_compl
    fun x hx h => apart x (sub hx.1) h hx.2
  obtain ⟨r, r_pos, out⟩ := exists_thin framed (isClosed_half 1 0) (hK.isClosed.isOpen_compl.preimage hk.continuous)
    fun x hx h => outer h ⟨x, hx, rfl⟩
  obtain ⟨s, s_pos, back⟩ := exists_thin framed (isClosed_half 0 1) (isOpen_interior.union compact.isClosed.isOpen_compl)
    fun x hx => (em (x ∈ C)).imp_left fun h => inner ⟨h, hx⟩
  refine ⟨min r s, lt_min r_pos s_pos, fun i j a ha b hb first second e => ?_⟩
  rw [← e, hC.eq_of_apply_notMem]
  exact e ▸ (back j b (tube_mono (min_le_right ..) hb) second).resolve_left
    fun h => out i a (tube_mono (min_le_left ..) ha) first (e ▸ interior_subset h)

theorem isFramed_splice (framed : IsFramed Ω T) (hk : IsMove (Ω \ joints T) k)
    (apart : Apart (Ω \ joints T) (k '' outward T) (homeward T)) : IsFramed Ω (splice k T) := by
  obtain ⟨C, compact, sub, hC⟩ := hk.exists_compact
  obtain ⟨r₁, pos₁, still⟩ := exists_thin framed (isClosed_eq (continuous_apply 0) (continuous_apply 1))
    compact.isClosed.isOpen_compl fun x hx h => (sub h).2 hx
  obtain ⟨r₂, pos₂, thin⟩ := exists_thin_apart framed hk apart
  obtain ⟨r₃, h⟩ := framed
  obtain ⟨r, pos, le₁, le₂, le₃⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ := ⟨min r₁ (min r₂ r₃), by have := h.pos; grind⟩
  replace h := h.mono pos le₃
  have cancel {i j a b} (ha : a ∈ tube r) (hb : b ∈ tube r) (e : splice k T i a = splice k T j b) : T i a = T j b := by
    unfold splice at e
    split_ifs at e with first second second
    · exact k.injective e
    · exact thin i j a (tube_mono le₂ ha) b (tube_mono le₂ hb) first (le_of_not_ge second) e
    · exact (thin j i b (tube_mono le₂ hb) a (tube_mono le₂ ha) second (le_of_not_ge first) e.symm).symm
    · exact e
  refine ⟨r, pos, fun i => ⟨?_, ?_⟩, fun i j a ha b hb e => h.disjoint i j a ha b hb (cancel ha hb e)⟩
  · have side (u v : Fin 2) : IsOpenIn ({a : R 2 × R 3 | a.1 u < a.1 v} ∩ tube r) (tube r) :=
      ⟨_, isOpen_lt (by fun_prop) (by fun_prop), rfl⟩
    refine isOpenEmb_of_cover (((hk.mono fun _ h => h.1).isPLEmb.comp (h.emb i)).toIsOpenEmb) (h.emb i).toIsOpenEmb
      ((side 1 0).union (isOpenIn_preimage (h.emb i).continuousOn (h.emb i).mapsTo (.diff compact.isClosed))) (side 0 1)
      (fun a ha => ?_) ?_ (fun a ha => (ite_eq_right (not_le.2 ha.1)).symm)
      fun a ha b hb e => (h.emb i).injOn ha hb (cancel ha hb e)
    · rcases lt_trichotomy (a.1 0) (a.1 1) with c | c | c
      exacts [.inr ⟨c, ha⟩, .inl (.inr ⟨⟨(h.emb i).mapsTo ha, still i a (tube_mono le₁ ha) c⟩, ha⟩),
        .inl (.inl ⟨c, ha⟩)]
    · rintro a (ha | ha)
      · exact (ite_eq_left (le_of_lt ha.1)).symm
      · simp [splice, hC.apply_eq ha.1.2]
  · have := (h.emb i).isSemilinear
    have := hk.isSemilinear
    unfold splice
    semilinear

/-- If `k` is a slide, then a homeomorphism takes the framed circles to the spliced ones. -/
theorem exists_move_splice (framed : IsFramed Ω T) {U : Set (R 4)} (hU : IsOpen U) (hk : IsSlide (U \ joints T) k)
    (apart : Apart (U \ joints T) (k '' outward T) (homeward T)) :
    ∃ h, IsMove U h ∧ SameGerm (fun i => h ∘ T i) (splice k T) := by
  obtain ⟨h, hh, agree⟩ := hk.avoids
    (hU.sdiff (isCurve_part framed (isClosed_eq (continuous_apply 0) (continuous_apply 1))).compact.isClosed)
    (isCurve_part framed (isClosed_half 1 0)) (isCurve_part framed (isClosed_half 0 1)) (apart_halves framed U) apart
  have fixes {g u v} (hg : IsMove ((U \ joints T) \ part T {x | x u ≤ x v}) g) :
      ∃ r > 0, ∀ i, ∀ a ∈ tube r, a.1 u ≤ a.1 v → g (T i a) = T i a := by
    obtain ⟨C, compact, sub, fix⟩ := hg.support
    obtain ⟨r, pos, thin⟩ := exists_thin framed (isClosed_half u v) compact.isClosed.isOpen_compl
      fun x hx h => (sub h).2 hx
    exact ⟨r, pos, fun i a ha side => fix _ (thin i a ha side)⟩
  obtain ⟨r, r_pos, first⟩ := fixes agree
  obtain ⟨s, s_pos, second⟩ := fixes hh
  refine ⟨h, hh.mono fun _ h => h.1.1, min r s, lt_min r_pos s_pos, fun i a ha => ?_⟩
  unfold splice
  split_ifs with side
  · exact (h.symm_apply_eq.1 (first i a (tube_mono (min_le_left ..) ha) side)).symm
  · exact second i a (tube_mono (min_le_right ..) ha) (le_of_not_ge side)

end FourSphere.Sliding
