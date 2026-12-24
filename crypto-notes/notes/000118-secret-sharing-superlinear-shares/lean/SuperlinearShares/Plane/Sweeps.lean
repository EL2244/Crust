import SuperlinearShares.Basic.Step

/-!
# Sweeps that fit together

Theorem 12.1. Every party gets a staircase, by revealing the shares of points in a sweep of its own. The sweeps of a
point and of a line through it pass through the same wedge, and there their staircases together fall by the length of
the secret.
-/

noncomputable section

namespace SuperlinearShares

open Finset AccessStructure

variable {P L V K ι : Type}

/-- Let a sweep reveal the sets `before i` and `after i` at the time `time i`. The falls of the staircase of `v` at
different times add up to at most the length of its share. -/
theorem Polymatroid.sum_sweep_le [DecidableEq V] (H : Polymatroid V) (v : V) (s : Finset ι) (time : ι → ℝ)
    (before after : ι → Finset V) (nested : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → time i ≤ time j → after i ⊆ before j) :
    ∑ i ∈ s, (H.cond v (before i) - H.cond v (after i)) ≤ H.cond v ∅ := by
  classical
  suffices ∀ B, (∀ i ∈ s, after i ⊆ B) →
      ∑ i ∈ s, (H.cond v (before i) - H.cond v (after i)) ≤ H.cond v ∅ - H.cond v B from
    (this _ fun i hi => subset_biUnion_of_mem after hi).trans (sub_le_self _ (H.cond_nonneg _ _))
  induction s using Finset.induction_on_max_value time with
  | empty => exact fun B _ => by simpa using H.cond_anti v (empty_subset B)
  | insert j s new last ih =>
    intro B later
    have earlier := ih (fun i hi j hj => nested i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) (before j)
      fun i hi => nested i (mem_insert_of_mem hi) j (mem_insert_self j s) (ne_of_mem_of_not_mem hi new) (last i hi)
    rw [sum_insert new]
    linarith [H.cond_anti v (later j (mem_insert_self j s))]

theorem bipartiteGraph_adj {E : Finset (P × L)} {v w : P ⊕ L} :
    (bipartiteGraph E).Adj v w ↔ ∃ e ∈ E, v = .inl e.1 ∧ w = .inr e.2 ∨ w = .inl e.1 ∧ v = .inr e.2 := by
  cases v <;> cases w <;> simp [bipartiteGraph]

/-- A drawing of a bipartite graph by distinct points and distinct lines that are not vertical. -/
structure Drawing (E : Finset (P × L)) where
  (x y : P → ℝ)
  (slope intercept : L → ℝ)
  points_distinct : ∀ p p', x p = x p' → y p = y p' → p = p'
  lines_distinct : ∀ ℓ ℓ', slope ℓ = slope ℓ' → intercept ℓ = intercept ℓ' → ℓ = ℓ'
  incident : ∀ p ℓ, (p, ℓ) ∈ E → y p = slope ℓ * x p + intercept ℓ

namespace Drawing

variable [Fintype P] {E : Finset (P × L)} (D : Drawing E) {p p' : P} {ℓ ℓ' : L}

open Classical in
/-- The wedge `K` of the points to the right of `p` and on or above `ℓ`. -/
def wedge (p : P) (ℓ : L) : Finset P := {r | D.x p < D.x r ∧ D.slope ℓ * D.x r + D.intercept ℓ ≤ D.y r}

open Classical in
/-- The wedge without the points on `ℓ`, which the ray has revealed just before it reaches `ℓ`. It plays the part of
the paper's `F`, the wedge of the previous line. -/
def openWedge (p : P) (ℓ : L) : Finset P := {r | D.x p < D.x r ∧ D.slope ℓ * D.x r + D.intercept ℓ < D.y r}

theorem openWedge_subset (p : P) (ℓ : L) : D.openWedge p ℓ ⊆ D.wedge p ℓ := fun r => by
  simpa [wedge, openWedge] using fun right above => ⟨right, above.le⟩

theorem no_neighbor {r : P} (h : r ∈ D.openWedge p ℓ) : (r, ℓ) ∉ E := fun edge =>
  (mem_filter.1 h).2.2.ne' (D.incident r ℓ edge)

/-- The sweep of a point is a ray that turns clockwise. -/
theorem nested_at_point (h' : (p, ℓ') ∈ E) (h : (p, ℓ) ∈ E) (ne : ℓ' ≠ ℓ) (le : D.slope ℓ ≤ D.slope ℓ') :
    D.wedge p ℓ' ⊆ D.openWedge p ℓ := by
  have meet := (D.incident p ℓ h).symm.trans (D.incident p ℓ' h')
  have steeper := le.lt_of_ne fun same => ne (D.lines_distinct _ _ same.symm (by rw [same] at meet; linarith))
  simp only [subset_iff, wedge, openWedge, mem_filter, mem_univ, true_and]
  exact fun r ⟨right, above⟩ => ⟨right, by linarith [mul_pos (sub_pos.2 steeper) (sub_pos.2 right)]⟩

/-- The sweep of a line goes from right to left. -/
theorem nested_at_line [DecidableEq P] (h' : (p', ℓ) ∈ E) (h : (p, ℓ) ∈ E) (ne : p' ≠ p) (le : D.x p ≤ D.x p') :
    insert p' (D.wedge p' ℓ) ⊆ D.wedge p ℓ := by
  have further := le.lt_of_ne fun same =>
    ne (D.points_distinct _ _ same.symm (by rw [D.incident p ℓ h, D.incident p' ℓ h', same]))
  simp only [subset_iff, mem_insert, wedge, mem_filter, mem_univ, true_and]
  rintro r (rfl | ⟨right, above⟩)
  exacts [⟨further, (D.incident r ℓ h').ge⟩, ⟨further.trans right, above⟩]

variable [Fintype L]

include D

/-- **The sum over all edges** (Lemma 12.3). Suppose that the two ends of each edge have information `s` in common,
given any points that are not joined to the line. Then the entropies total at least `s` for each edge. -/
theorem edges_le [DecidableEq V] (H : Polymatroid V) (point : P → V) (line : L → V) {s : ℝ}
    (common : ∀ p ℓ, (p, ℓ) ∈ E → ∀ F : Finset P, (∀ r ∈ F, (r, ℓ) ∉ E) →
      s ≤ H.cond (point p) (F.image point) - H.cond (point p) (insert (line ℓ) (F.image point))) :
    #E * s ≤ ∑ p, H.cond (point p) ∅ + ∑ ℓ, H.cond (line ℓ) ∅ := by
  classical
  let fallOfPoint (p : P) (ℓ : L) : ℝ :=
    H.cond (point p) ((D.openWedge p ℓ).image point) - H.cond (point p) ((D.wedge p ℓ).image point)
  let fallOfLine (p : P) (ℓ : L) : ℝ :=
    H.cond (line ℓ) ((D.wedge p ℓ).image point) - H.cond (line ℓ) ((insert p (D.wedge p ℓ)).image point)
  -- Equation (12.1).
  have edge (e) (he : e ∈ E) : s ≤ fallOfPoint e.1 e.2 + fallOfLine e.1 e.2 := by
    simp only [fallOfPoint, fallOfLine, image_insert]
    linarith [common e.1 e.2 he (D.openWedge e.1 e.2) fun _ => D.no_neighbor,
      H.cond_sub_cond_comm (point e.1) (line e.2) ((D.wedge e.1 e.2).image point),
      H.cond_anti (point e.1)
        (insert_subset_insert (line e.2) (image_subset_image (f := point) (D.openWedge_subset e.1 e.2)))]
  have points : ∑ e ∈ E, fallOfPoint e.1 e.2 ≤ ∑ p, H.cond (point p) ∅ := by
    rw [sum_finset_product' E univ (fun p => {ℓ | (p, ℓ) ∈ E}) (by simp)]
    exact sum_le_sum fun p _ => H.sum_sweep_le _ _ (-D.slope ·) _ _ fun ℓ' h' ℓ h ne le =>
      image_subset_image (D.nested_at_point (mem_filter.1 h').2 (mem_filter.1 h).2 ne (neg_le_neg_iff.1 le))
  have lines : ∑ e ∈ E, fallOfLine e.1 e.2 ≤ ∑ ℓ, H.cond (line ℓ) ∅ := by
    rw [sum_finset_product_right' E univ (fun ℓ => {p | (p, ℓ) ∈ E}) (by simp)]
    exact sum_le_sum fun ℓ _ => H.sum_sweep_le _ _ (-D.x ·) _ _ fun p' h' p h ne le =>
      image_subset_image (D.nested_at_line (mem_filter.1 h').2 (mem_filter.1 h).2 ne (neg_le_neg_iff.1 le))
  have all := sum_le_sum edge
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at all
  linarith

/-- The bound for a graph that has a drawing, inside any larger graph `G` of which it is an induced subgraph. -/
theorem edges_le_entropy {G : SimpleGraph V} (e : bipartiteGraph E ↪g G) {σ : Scheme V K} {η₁ η₂ : ℝ}
    (h : σ.IsNearlyPerfectFor (ofGraph G) η₁ η₂) :
    #E * ((1 - η₁ - 2 * η₂) * σ.secretEntropy) ≤ ∑ v, σ.shareEntropy (e v) := by
  classical
  refine le_trans ?_ (sum_le_sum fun v _ => σ.cond_le_shareEntropy σ.secret (e v) ∅)
  rw [Fintype.sum_sum_type]
  refine D.edges_le _ (fun p => e (.inl p)) (fun ℓ => e (.inr ℓ)) fun p ℓ edge F none => h.step ?_ ?_ ?_
  · simp [ofGraph, bipartiteGraph_adj]
  · simpa [ofGraph, bipartiteGraph_adj] using none
  · simp [ofGraph, bipartiteGraph_adj, edge]

end Drawing

/-- A line is the set of solutions of one linear equation. -/
theorem exists_equation {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (line : Module.finrank ℝ ℓ.direction = 1) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p, p ∈ ℓ ↔ a * p.1 + b * p.2 = c := by
  obtain rfl | ⟨o, ho⟩ := ℓ.eq_bot_or_nonempty
  · rw [AffineSubspace.direction_bot, finrank_bot] at line
    omega
  obtain ⟨⟨⟨u, v⟩, along⟩, nonzero, spans⟩ := finrank_eq_one_iff'.1 line
  have proper : v ≠ 0 ∨ u ≠ 0 := by
    contrapose! nonzero
    simp [nonzero]
  refine ⟨v, -u, v * o.1 - u * o.2, by simpa using proper, fun p => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ho]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, ht⟩ := spans ⟨_, h⟩
    obtain ⟨hx, hy⟩ : t * u = p.1 - o.1 ∧ t * v = p.2 - o.2 := Prod.ext_iff.1 (congrArg Subtype.val ht)
    linear_combination u * hy - v * hx
  · obtain ⟨t, hx, hy⟩ : ∃ t, t * u = p.1 - o.1 ∧ t * v = p.2 - o.2 := by
      rcases proper with hv | hu
      exacts [⟨(p.2 - o.2) / v, by grind⟩, ⟨(p.1 - o.1) / u, by grind⟩]
    exact (Prod.ext hx hy : t • (u, v) = p -ᵥ o) ▸ ℓ.direction.smul_mem t along

/-- After a shear, none of finitely many lines is vertical. -/
theorem exists_drawing {P : Finset (ℝ × ℝ)} {L : Finset (AffineSubspace ℝ (ℝ × ℝ))} {E : Finset (P × L)}
    (lines : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) (incident : ∀ e ∈ E, e.1.val ∈ e.2.val) :
    Nonempty (Drawing E) := by
  classical
  choose a b c proper equation using fun ℓ : L => exists_equation (lines ℓ ℓ.2)
  obtain ⟨t, generic⟩ := Infinite.exists_notMem_finset (univ.image fun ℓ => b ℓ / a ℓ)
  have slanted (ℓ) : b ℓ - a ℓ * t ≠ 0 := fun vertical => by
    have ha : a ℓ ≠ 0 := fun ha => (proper ℓ).elim (· ha) (· (by simpa [ha] using vertical))
    exact generic (mem_image.2 ⟨ℓ, mem_univ _, (div_eq_iff ha).2 (by linarith)⟩)
  have graph (ℓ : L) (p : ℝ × ℝ) :
      p ∈ ℓ.val ↔ p.2 = -a ℓ / (b ℓ - a ℓ * t) * (p.1 + t * p.2) + c ℓ / (b ℓ - a ℓ * t) := by
    rw [equation ℓ, div_mul_eq_mul_div, ← add_div, eq_div_iff (slanted ℓ)]
    constructor <;> intro <;> linarith
  exact ⟨{
    x p := p.val.1 + t * p.val.2
    y p := p.val.2
    slope ℓ := -a ℓ / (b ℓ - a ℓ * t)
    intercept ℓ := c ℓ / (b ℓ - a ℓ * t)
    points_distinct p p' hx hy := Subtype.ext (Prod.ext (by rw [hy] at hx; linarith) hy)
    lines_distinct ℓ ℓ' slope intercept := Subtype.ext (SetLike.ext fun p => by rw [graph, graph, slope, intercept])
    incident p ℓ edge := (graph ℓ p).1 (incident _ edge) }⟩

/-- **Remark 12.4.** -/
theorem points_and_lines_with_errors : PointsAndLinesWithErrors := fun _ _ _ lines incident _ _ _ _ h =>
  (exists_drawing lines incident).elim fun D => D.edges_le_entropy .refl h

/-- **Theorem 12.1.** -/
theorem points_and_lines : PointsAndLines := fun P L E lines incident K σ perfect => by
  simpa only [mul_zero, sub_zero, one_mul]
    using points_and_lines_with_errors P L E lines incident K σ 0 0 perfect.nearly

end SuperlinearShares
