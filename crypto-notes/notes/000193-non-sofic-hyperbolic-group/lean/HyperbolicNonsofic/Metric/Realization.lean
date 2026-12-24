import HyperbolicNonsofic.Curvature.TriangleComplex
import HyperbolicNonsofic.Metric.Gluing
import HyperbolicNonsofic.Metric.Triangle
import HyperbolicNonsofic.Topology.Simplices

/-!
# The piecewise hyperbolic metric

Each triangle of the complex is made a copy of the hyperbolic triangle with angles π/4, π/3 and π/3, according to the
types of its vertices. The distance in the complex is the largest one that, within each triangle, is at most the
hyperbolic distance. (Equivalently, it is the infimum of the lengths of paths.)
-/

noncomputable section

namespace HyperbolicNonsofic.TriangleComplex

open AbstractSimplicialComplex Finset

variable {V : Type} [Fintype V] [DecidableEq V] {Y : TriangleComplex V}

/-- The points of the realization, without their topology. -/
@[ext] structure Space (Y : TriangleComplex V) where
  val : V → ℝ
  mem : val ∈ Y.toSimplicial.realization

namespace Space

variable {p q : Y.Space} {v a b x : V}

/-- The points of the realization are those of `Space`. -/
def ofRealization : Y.toSimplicial.realization ≃ Y.Space where
  toFun p := ⟨p.1, p.2⟩
  invFun p := ⟨p.1, p.2⟩

theorem nonneg (p : Y.Space) (v : V) : 0 ≤ p.val v := (realization_subset_stdSimplex p.mem).1 v

/-! ## The points of a triangle -/

/-- The point lies in the closed triangle `vab`. -/
def In (p : Y.Space) (v a b : V) : Prop := ∀ x, p.val x ≠ 0 → x = v ∨ x = a ∨ x = b

/-- The two points lie in a common triangle. -/
def SameTriangle (p q : Y.Space) : Prop := ∃ v a b, Y.Tri v a b ∧ p.In v a b ∧ q.In v a b

theorem In.rotate (h : p.In v a b) : p.In a b v := fun x hx => (h x hx).rotate

theorem SameTriangle.symm : SameTriangle p q → SameTriangle q p := fun ⟨v, a, b, t, hp, hq⟩ => ⟨v, a, b, t, hq, hp⟩

theorem sameTriangle_of_support (h : ∀ x, 0 < p.val x → 0 < q.val x) : SameTriangle p q := by
  obtain ⟨s, ⟨-, v, a, b, t, hs⟩, mem⟩ := mem_realization.1 q.mem
  have : q.In v a b := fun x hx => by simpa using hs (mem_of_weight_ne_zero mem hx)
  exact ⟨v, a, b, t, fun x hx => this x (h x ((p.nonneg x).lt_of_ne' hx)).ne', this⟩

theorem SameTriangle.at_vertex (h : SameTriangle p q) (hv : 0 < p.val v) :
    ∃ a b, Y.Tri v a b ∧ p.In v a b ∧ q.In v a b := by
  obtain ⟨u, a, b, t, hp, hq⟩ := h
  obtain rfl | rfl | rfl := hp v hv.ne'
  exacts [⟨_, _, t, hp, hq⟩, ⟨_, _, t.rotate, hp.rotate, hq.rotate⟩,
    ⟨_, _, t.rotate.rotate, hp.rotate.rotate, hq.rotate.rotate⟩]

/-- The weight of a point on the vertices of each type. -/
def shape (p : Y.Space) : Barycentric := stdSimplex.map Y.type ⟨p.val, realization_subset_stdSimplex p.mem⟩

theorem In.weight_type (h : p.In v a b) (t : Y.Tri v a b) : p.shape (Y.type v) = p.val v := by
  rw [shape, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine sum_eq_single_of_mem v (by simp) fun x hx ne => by_contra fun nonzero => ?_
  have := Y.type_succ t
  have := Y.type_succ t.rotate
  have := (mem_filter.1 hx).2
  obtain rfl | rfl := (h x nonzero).resolve_left ne <;> omega

theorem In.weight_eq (h : p.In v a b) (t : Y.Tri v a b) :
    ⇑(p.shape.rotate (Y.type v)) = ![p.val v, p.val a, p.val b] := by
  rw [← h.weight_type t, ← h.rotate.weight_type t.rotate, ← h.rotate.rotate.weight_type t.rotate.rotate,
    Y.type_succ t.rotate, Y.type_succ t, add_assoc]
  ext j
  fin_cases j <;> simp

theorem exists_in (t : Y.Tri v a b) (c : Barycentric) : ∃ p : Y.Space, p.In v a b ∧ p.shape.rotate (Y.type v) = c := by
  have mem : ∑ j, c j • (Pi.single (![v, a, b] j) 1 : V → ℝ) ∈ simplex {v, a, b} :=
    (convex_simplex _).sum_mem (by simp) (by simp) fun j _ => single_mem_simplex (by fin_cases j <;> simp)
  let p : Y.Space := ⟨_, simplex_subset (t.insert_mem_faces subset_rfl) mem⟩
  have h : p.In v a b := fun x hx => by simpa using mem_of_weight_ne_zero mem hx
  refine ⟨p, h, ?_⟩
  ext j
  rw [h.weight_eq t]
  fin_cases j <;> simp [p, Fin.sum_univ_three, t.arc₁₂.ne, t.arc₂₃.ne, t.arc₃₁.ne]

/-- Within a triangle, a point is determined by its `shape`. -/
theorem SameTriangle.dist_val_le (h : SameTriangle p q) (v : V) :
    dist (p.val v) (q.val v) ≤ dist (p.shape (Y.type v)) (q.shape (Y.type v)) := by
  obtain pos | zero := (p.nonneg v).lt_or_eq
  · obtain ⟨a, b, t, hp, hq⟩ := h.at_vertex pos
    rw [hp.weight_type t, hq.weight_type t]
  obtain pos | zero' := (q.nonneg v).lt_or_eq
  · obtain ⟨a, b, t, hq, hp⟩ := h.symm.at_vertex pos
    rw [hp.weight_type t, hq.weight_type t]
  · rw [← zero, ← zero', dist_self]; exact dist_nonneg

/-! ## The distance -/

/-- Folding lays all the triangles on the model triangle, with the vertices of type `i` at the origin. -/
def fold (i : Fin 3) (p : Y.Space) : Hyperboloid := p.shape.place i

theorem dist_fold (i : Fin 3) (p q : Y.Space) : dist (fold i p) (fold i q) = dist (fold 0 p) (fold 0 q) :=
  Barycentric.dist_place ..

/-- The amounts by which a function that is 1-Lipschitz on each triangle can rise from `p` to `q`. -/
def rises (p q : Y.Space) : Set ℝ := {F q - F p | (F) (_ : PiecewiseShort SameTriangle (fold 0) F)}

/-- In a connected complex, any two points are joined by a chain of triangles. -/
theorem bddAbove_rises (connected : Y.graph.Connected) (p q : Y.Space) : BddAbove (rises p q) := by
  have step {q q'} (h : SameTriangle q q') : BddAbove (rises p q) → BddAbove (rises p q') := fun ⟨C, hC⟩ =>
    ⟨C + dist (fold 0 q) (fold 0 q'), by rintro _ ⟨F, hF, rfl⟩; linarith [hC ⟨F, hF, rfl⟩, hF q q' h]⟩
  let corner (v : V) : Y.Space := ⟨Pi.single v 1, (Y.toSimplicial.vertexPoint v).2⟩
  have mem {v a b} : (corner v).In v a b := by simp [In, corner, Pi.single_apply]
  have arc {u v} : Y.Arc u v → SameTriangle (corner u) (corner v) := fun ⟨w, t⟩ => ⟨u, v, w, t, mem, mem.rotate.rotate⟩
  obtain ⟨u, _, _, t, hp, -⟩ := sameTriangle_of_support (p := p) fun _ => id
  obtain ⟨v, _, _, t', hq, -⟩ := sameTriangle_of_support (p := q) fun _ => id
  refine step ⟨_, _, _, t', mem, hq⟩ <| (connected.1 u v).imp (P := fun v => BddAbove (rises p (corner v)))
    (fun _ _ adj => step (adj.elim arc fun h => (arc h).symm)) (step ⟨_, _, _, t, hp, mem⟩ ⟨0, ?_⟩)
  rintro _ ⟨F, -, rfl⟩
  exact (sub_self _).le

instance : Dist Y.Space := ⟨fun p q => sSup (rises p q)⟩

theorem dist_le {C : ℝ} (h : ∀ F, PiecewiseShort SameTriangle (fold 0) F → F q - F p ≤ C) : dist p q ≤ C :=
  csSup_le ⟨_, fun _ => 0, fun _ _ _ => (sub_self _).trans_le dist_nonneg, rfl⟩ fun _ ⟨F, hF, e⟩ => e ▸ h F hF

theorem SameTriangle.dist_le (h : SameTriangle p q) (i : Fin 3) : dist p q ≤ dist (fold i p) (fold i q) :=
  Space.dist_le fun _ hF => dist_fold i p q ▸ hF p q h

variable [connected : Fact Y.graph.Connected]

theorem le_dist {F} (hF : PiecewiseShort SameTriangle (fold 0) F) (p q : Y.Space) : F q - F p ≤ dist p q :=
  le_csSup (bddAbove_rises connected.out p q) ⟨F, hF, rfl⟩

instance : PseudoMetricSpace Y.Space where
  dist_self p := le_antisymm (dist_le fun _ _ => (sub_self _).le)
    (by simpa using le_dist (F := fun _ => 0) (fun _ _ _ => (sub_self _).trans_le dist_nonneg) p p)
  dist_comm p q := by
    have (p q : Y.Space) : dist p q ≤ dist q p := dist_le fun F hF => neg_sub_neg (F p) (F q) ▸
      le_dist (F := (-F ·)) (fun x y h => by rw [neg_sub_neg, dist_comm]; exact hF y x h.symm) q p
    exact (this p q).antisymm (this q p)
  dist_triangle p q r := dist_le fun F hF => by linarith [le_dist hF p q, le_dist hF q r]

theorem isGlued (Y : TriangleComplex V) [Fact Y.graph.Connected] (i : Fin 3) :
    IsGlued SameTriangle (fold (Y := Y) i) where
  refl _ := sameTriangle_of_support fun _ => id
  symm := SameTriangle.symm
  short hF := le_dist fun p q h => dist_fold i p q ▸ hF p q h

end Space

end HyperbolicNonsofic.TriangleComplex
