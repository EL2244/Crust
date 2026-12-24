import FourSphere.Sliding.Nudges
import FourSphere.Semilinear.Cells

/-!
# General position

In four dimensions, almost every translation takes a polygonal curve off a surface that is ruled by parallel lines.
-/
namespace FourSphere.Sliding

open Set Metric Equiv MeasureTheory

section Curves

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {X Y : Set E}

/-- A compact subset of finitely many lines. -/
structure IsCurve (X : Set E) : Prop where
  compact : IsCompact X
  lines : ∃ L : Set (E × E), L.Finite ∧ ∀ x ∈ X, ∃ l ∈ L, ∃ t : ℝ, x = l.1 + t • l.2

theorem IsCurve.inter (hX : IsCurve X) (hY : IsClosed Y) : IsCurve (X ∩ Y) :=
  ⟨hX.compact.inter_right hY, hX.lines.imp fun _ h => ⟨h.1, fun x hx => h.2 x hx.1⟩⟩

theorem IsCurve.union : IsCurve X → IsCurve Y → IsCurve (X ∪ Y)
  | ⟨hX, L, hL, onL⟩, ⟨hY, M, hM, onM⟩ => ⟨hX.union hY, L ∪ M, hL.union hM, fun x hx =>
    hx.elim (fun h => (onL x h).imp fun _ => .imp_left .inl) fun h => (onM x h).imp fun _ => .imp_left .inr⟩

theorem IsCurve.iUnion {ι : Type} [Finite ι] {X : ι → Set E} (h : ∀ i, IsCurve (X i)) : IsCurve (⋃ i, X i) := by
  choose L hL onL using fun i => (h i).lines
  refine ⟨isCompact_iUnion fun i => (h i).compact, ⋃ i, L i, finite_iUnion hL, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact (onL i x hi).imp fun _ => .imp_left (mem_iUnion_of_mem i)

theorem IsCurve.image [Coords E] [Coords F] {f : E → F} (hX : IsCurve X) (hf : IsSemilinearMap f)
    (cont : ContinuousOn f X) : IsCurve (f '' X) := by
  obtain ⟨pieces, cover, affine⟩ := hf.exists_affine_pieces
  choose! A b eq using fun C hC => (affine C hC).2.2
  obtain ⟨L, hL, onL⟩ := hX.lines
  refine ⟨hX.compact.image_of_continuousOn cont, _, pieces.finite_toSet.image2 (fun C l => (A C l.1 + b C, A C l.2)) hL, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨C, hC, mem⟩ := cover x
  obtain ⟨l, hl, t, rfl⟩ := onL x hx
  exact ⟨_, ⟨C, hC, l, hl, rfl⟩, t, by rw [eq C hC _ mem, map_add, map_smul, add_right_comm]⟩

end Curves

variable {A B X Y K O U : Set (R 4)} {u : R 4}

theorem IsCurve.move {h : Perm (R 4)} (hX : IsCurve X) (hh : IsMove U h) : IsCurve (h '' X) :=
  hX.image hh.isSemilinear hh.continuous.continuousOn

/-- Three vectors span a null set in `ℝ⁴`. -/
theorem volume_span (d : Fin 3 → R 4) : volume (Submodule.span ℝ (range d) : Set (R 4)) = 0 :=
  Measure.addHaar_submodule _ _ fun top => by simpa using finrank_le_of_span_eq_top top

/-- A generic translation takes the curve `X` off all the lines in the direction `u` that meet the curve `Y`. -/
theorem exists_generic (hX : IsCurve X) (hY : IsCurve Y) (u : R 4) {ε : ℝ} (pos : 0 < ε) :
    ∃ v, IsRational v ∧ ‖v‖ < ε ∧ ∀ x ∈ X, ∀ s : ℝ, x + v + s • u ∉ Y := by
  obtain ⟨L, hL, onL⟩ := hX.lines
  obtain ⟨M, hM, onM⟩ := hY.lines
  let bad := ⋃ a ∈ L ×ˢ M, (· + (a.1.1 - a.2.1)) ⁻¹' Submodule.span ℝ (range ![a.1.2, a.2.2, u])
  have closed : IsClosed bad :=
    (hL.prod hM).isClosed_biUnion fun _ _ => (Submodule.closed_of_finiteDimensional _).preimage (by fun_prop)
  have null : volume bad = 0 := (measure_biUnion_null_iff (hL.prod hM).countable).2 fun _ _ => by
    rw [measure_preimage_add_right, volume_span]
  obtain ⟨w, hw⟩ := not_subset.1 fun sub => (measure_ball_pos volume (0 : R 4) pos).ne' (measure_mono_null sub null)
  obtain ⟨v, hv, short, good⟩ := exists_isRational_mem (isOpen_ball.sdiff closed) hw
  refine ⟨v, hv, mem_ball_zero_iff.1 short, fun x hx s hit => ?_⟩
  obtain ⟨l, hl, r, rfl⟩ := onL x hx
  obtain ⟨m, hm, t, eq⟩ := onM _ hit
  refine good (mem_biUnion (x := (l, m)) ⟨hl, hm⟩ ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![-r, t, -s], ?_⟩))
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  linear_combination (norm := module) -eq

/-- A generic nudge takes the curve `A` off a compact part `B` of a ruled surface, if it has full strength where they
meet. -/
theorem exists_generic_nudge (hA : IsCurve A) (hB : IsCompact B) (hY : IsCurve Y)
    (ruled : ∀ x ∈ B, ∃ s : ℝ, x + s • u ∈ Y) (meet : A ∩ B ⊆ interior K) (n : Nudges K O) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, IsRational v ∧ ‖v‖ < ε ∧ ∀ x ∈ A, x + n.f x • v ∉ B := by
  obtain ⟨δ, pos, far⟩ := ((hA.compact.diff (isOpen_interior (s := K))).prod hB).exists_forall_le' (a := 0)
    (f := fun a => ‖a.2 - a.1‖) (by fun_prop)
    fun a ha => norm_pos_iff.2 (sub_ne_zero.2 fun e => ha.1.2 (meet ⟨ha.1.1, e ▸ ha.2⟩))
  obtain ⟨v, hv, short, off⟩ := exists_generic hA hY u (lt_min hε pos)
  rw [lt_min_iff] at short
  refine ⟨v, hv, short.1, fun x hx hit => ?_⟩
  by_cases near : x ∈ interior K
  · rw [n.eq_one x (interior_subset near), one_smul] at hit
    exact (ruled _ hit).elim (off x hx)
  · have := far (x, _) ⟨⟨hx, near⟩, hit⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (n.mem_Icc x).1] at this
    linarith [mul_le_of_le_one_left (norm_nonneg v) (n.mem_Icc x).2, short.2]

/-- **General position.** A curve can be slid off a compact part of a ruled surface, near the points where they meet. -/
theorem exists_slide_off (hA : IsCurve A) (hB : IsCompact B) (hY : IsCurve Y) (ruled : ∀ x ∈ B, ∃ s : ℝ, x + s • u ∈ Y)
    (hO : IsOpen O) (meet : A ∩ B ⊆ O) : ∃ p, IsSlide O p ∧ ∀ x ∈ A, p x ∉ B := by
  obtain ⟨K, hK, meet, sub⟩ := exists_compact_between (hA.compact.inter_right hB.isClosed) hO meet
  obtain ⟨n⟩ := nonempty_nudges hK hO sub
  obtain ⟨v, hv, short, off⟩ := exists_generic_nudge hA hB hY ruled meet n n.pos
  obtain ⟨p, hp, apply⟩ := n.exists_slide v hv short
  exact ⟨p, hp, fun x hx => apply x ▸ off x hx⟩

end FourSphere.Sliding
