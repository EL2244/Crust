import RelationGap.Background.Cells.Skeleta

/-!
# Recognizing a finite CW complex

Mathlib's definition asks that each characteristic map be a homeomorphism on the open disc. In a Hausdorff space this is
automatic, because the closed disc is compact.
-/

open Set Topology
open Metric (ball closedBall ball_subset_closedBall)

namespace RelationGap

/-- Suppose that a Hausdorff space is partitioned by finitely many open cells, and that the boundary of each lies in cells
of lower dimension. Then it is a CW complex with these cells. -/
theorem exists_cwSpace {X : Type} [TopologicalSpace X] [T2Space X] {Cell : ℕ → Type} [Finite (Σ n, Cell n)]
    (Φ : ∀ {n}, Cell n → C(Disc n, X))
    (partition : Function.Bijective fun p : Σ n, Cell n × {x // x ∉ Disc.sphere n} => Φ p.2.1 p.2.2)
    (boundary : ∀ {n} (e : Cell n), ∀ x ∈ Disc.sphere n, ∃ m < n, ∃ f : Cell m, ∃ y ∉ Disc.sphere m, Φ f y = Φ e x) :
    ∃ (Y : CWSpace) (h : X ≃ₜ Y) (cell : ∀ n, Cell n ≃ Y.Cell n),
      Y.IsFinite ∧ ∀ n e x, Y.map (cell n e) x = h (Φ e x) := by
  classical
  -- Extend the characteristic maps to ℝⁿ in any way.
  let φ {n} (e : Cell n) (v : Fin n → ℝ) : X := Φ e (if h : v ∈ closedBall 0 1 then ⟨v, h⟩ else 0)
  have hφ {n} (e : Cell n) {v} (h : v ∈ closedBall 0 1) : φ e v = Φ e ⟨v, h⟩ := congrArg (Φ e) (dite_eq_left h)
  have continuous {n} (e : Cell n) : ContinuousOn (φ e) (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 ((Φ e).continuous.congr fun v => (hφ e v.2).symm)
  let inside {n} {v : Fin n → ℝ} (hv : v ∈ ball 0 1) : {x // x ∉ Disc.sphere n} :=
    ⟨⟨v, ball_subset_closedBall hv⟩, (mem_ball_zero_iff.1 hv).ne⟩
  -- An interior point of a disc is identified with no other point of that disc.
  have injective {n} (e : Cell n) {v w} (hv : v ∈ ball 0 1) (hw : w ∈ closedBall 0 1) (h : φ e v = φ e w) : v = w := by
    rw [hφ e (ball_subset_closedBall hv), hφ e hw] at h
    by_cases hS : ‖w‖ = 1
    · obtain ⟨m, hm, f, y, hy, h'⟩ := boundary e ⟨w, hw⟩ hS
      exact (hm.ne congr($(@partition.1 ⟨m, f, y, hy⟩ ⟨n, e, inside hv⟩ (h'.trans h.symm)).1)).elim
    · cases @partition.1 ⟨n, e, inside hv⟩ ⟨n, e, ⟨w, hw⟩, hS⟩ h
      rfl
  let chart n (e : Cell n) : PartialEquiv (Fin n → ℝ) X :=
    InjOn.toPartialEquiv (φ e) (ball 0 1) fun _ hv _ hw => injective e hv (ball_subset_closedBall hw)
  have continuous_symm n (e : Cell n) : ContinuousOn (chart n e).symm (chart n e).target := by
    refine continuousOn_iff_isClosed.2 fun T hT => ⟨φ e '' (closedBall 0 1 ∩ T),
      (((isCompact_closedBall 0 1).inter_right hT).image_of_continuousOn ((continuous e).mono inter_subset_left)).isClosed,
      Set.ext fun _ => and_congr_left ?_⟩
    rintro ⟨v, hv, rfl⟩
    rw [mem_preimage, show (chart n e).symm (φ e v) = v from (chart n e).left_inv hv]
    exact ⟨fun h => ⟨v, ⟨ball_subset_closedBall hv, h⟩, rfl⟩, fun ⟨w, hw, h⟩ => injective e hv hw.1 h.symm ▸ hw.2⟩
  obtain ⟨d, hd⟩ := Finite.exists_le (Sigma.fst (β := Cell))
  let cells : CWComplex (univ : Set X) := .mkFinite univ Cell chart
    (eventually_isEmpty_cell := (Filter.eventually_gt_atTop d).mono fun n hn => ⟨fun e => hn.not_ge (hd ⟨n, e⟩)⟩)
    (finite_cell := fun n => .of_injective _ (@sigma_mk_injective _ Cell n))
    (source_eq := fun _ _ => rfl) (continuousOn := fun _ => continuous) (continuousOn_symm := continuous_symm)
    (pairwiseDisjoint' := fun ⟨m, e⟩ _ ⟨n, f⟩ _ ne => disjoint_image_image fun v hv w hw (h : φ e v = φ f w) => by
      rw [hφ e (ball_subset_closedBall hv), hφ f (ball_subset_closedBall hw)] at h
      cases @partition.1 ⟨m, e, inside hv⟩ ⟨n, f, inside hw⟩ h
      exact ne rfl)
    (mapsTo_iff_image_subset := fun n e v hv =>
      have ⟨m, hm, f, y, _, h⟩ := boundary e ⟨v, Metric.sphere_subset_closedBall hv⟩ (mem_sphere_zero_iff_norm.1 hv)
      mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨f, y, y.2, (hφ f y.2).trans (h.trans (hφ e _).symm)⟩⟩)
    (union' := eq_univ_of_forall <| partition.2.forall.2 fun ⟨n, e, x, _⟩ => mem_iUnion₂.2 ⟨n, e, x, x.2, hφ e x.2⟩)
  exact ⟨⟨X⟩, .refl X, fun _ => .refl _, RelCWComplex.finite_of_finite_cells ‹_›, fun _ e x => hφ e x.2⟩

/-- There is a complex with one vertex and nothing else. -/
theorem exists_point : ∃ Y : CWSpace, Y.IsFinite ∧ Y.DimLE 0 ∧ Nonempty (Unique (Y.Cell 0)) := by
  let Y : CWSpace := ⟨Unit⟩
  have vertex : Unique (Y.Cell 0) := (Equiv.Set.univ Unit).unique
  refine ⟨Y, RelCWComplex.finite_of_finite_cells (.of_surjective (Sigma.mk (β := Y.Cell) 0) ?_), ?_, ⟨vertex⟩⟩
  · exact fun | ⟨0, e⟩ => ⟨e, rfl⟩ | ⟨_ + 1, e⟩ => PEmpty.elim e
  · exact fun | _ + 1, _ => inferInstanceAs (IsEmpty PEmpty)

end RelationGap
