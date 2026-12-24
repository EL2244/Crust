import ConcreteGap.Cut.Field.Markov
import ConcreteGap.Cut.Field.Profile
import ConcreteGap.Cut.Transfer.Raising
import ConcreteGap.Cut.Transfer.Spectrum

/-!
# A field of finite range

The Markov field is replaced by a sum of moving averages of independent Gaussians, with exactly the same covariances on the ball
that the rule reads. If every Gaussian above a vertex of a finite graph moves by at most `u`, the field moves by at most some `y`.
The constant `Λ` bounds the total price of raising the field by `y` on the balls around all vertices.
-/

noncomputable section
namespace ConcreteGap
open Polynomial Finset Matrix CubicGraph

/-- The moving averages, and the numbers that bound their constant `Λ`. -/
structure MovingAverage (F : MarkovField) (R : ℕ) (Λ : ℝ) where
  /-- The number of Gaussians at each vertex. -/
  n : ℕ
  /-- Each average, as a polynomial in the adjacency operator, and one whose weights bound it in absolute value. -/
  (kernel majorant : Fin n → ℝ[X])
  (p t : ℕ → ℝ)
  (α β : ℝ)
  majorizes : ∀ a, Majorizes (majorant a) (kernel a)
  α_nonneg : 0 ≤ α
  β_nonneg : 0 ≤ β
  two_le : 2 ≤ Λ
  /-- The covariances on the ball are those of the Markov field. -/
  covariance : ∀ d ≤ 2 * R + 2, ∑ a, profile (kernel a * kernel a) d = F.covariance d
  /-- They are at least those of a scaled random walk. -/
  walk : DominatesWalk R p t F.covariance
  /-- The price of an edge is at most a quadratic form. -/
  edge : ∀ s s', 0 ≤ s → 0 ≤ s' → arcCost R p t s s' + arcCost R p t s' s ≤ α * (s + s') ^ 2 + β * (s - s') ^ 2
  /-- This form, applied to the moving averages, is at most `Λ` at every possible eigenvalue. -/
  spectrum : ∀ μ, -3 ≤ μ → μ ≤ 3 → (α * (3 + μ) + β * (3 - μ)) * ∑ a, (majorant a).eval μ ^ 2 ≤ Λ

/-- The parameters of the field are in range, and on the ball of depth `R` it is a moving average with the constant `Λ`. -/
def MarkovField.HasMovingAverage (F : MarkovField) (R : ℕ) (Λ : ℝ) : Prop := F.Valid ∧ Nonempty (MovingAverage F R Λ)

namespace MovingAverage
variable {F : MarkovField} {R : ℕ} {Λ : ℝ} (K : MovingAverage F R Λ) {V : Type}

/-- The field on any cubic graph, made from the Gaussians `x`. -/
def field (G : CubicGraph V) (x : Fin K.n × V → ℝ) (v : V) : ℝ := ∑ a, G.average (K.kernel a) (fun w => x (a, w)) v

theorem exists_range : ∃ S, ∀ a, ∀ v ∈ treeBall R, Supports S (K.kernel a) v := by
  classical
  choose S supports using fun a => exists_supports (K.kernel a)
  exact ⟨univ.biUnion fun a => (treeBall R).biUnion (S a), fun a v mem =>
    supports a v _ fun w hw => mem_biUnion.2 ⟨a, mem_univ a, mem_biUnion.2 ⟨v, mem, hw⟩⟩⟩

/-- The vertices of the tree whose Gaussians enter the field on the ball. -/
def range : Finset TreeVertex := K.exists_range.choose

/-- The coefficients of the field at a vertex of the ball. -/
def row (v : TreeVertex) (k : Fin K.n × K.range) : ℝ := profile (K.kernel k.1) (treeDist v k.2)

theorem row_dot {v : TreeVertex} (mem : v ∈ treeBall R) (x : Fin K.n × TreeVertex → ℝ) :
    (K.row v ⬝ᵥ fun k => x (k.1, k.2)) = K.field tree x v := by
  rw [dotProduct, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => (sum_coe_sort K.range fun w => profile (K.kernel a) (treeDist v w) * x (a, w)).trans
    (K.exists_range.choose_spec a v mem _).symm

theorem row_dot_row (v : TreeVertex) (hv : v ∈ treeBall R) (w : TreeVertex) (hw : w ∈ treeBall R) :
    K.row v ⬝ᵥ K.row w = F.covariance (treeDist v w) := by
  obtain ⟨c, -, -, -, distance⟩ := exists_common_ancestor v w
  rw [← K.covariance _ (by linarith [mem_treeBall.1 hv, mem_treeBall.1 hw]), dotProduct, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ =>
    (sum_coe_sort K.range fun s => profile (K.kernel a) (treeDist v s) * profile (K.kernel a) (treeDist w s)).trans
      ((K.exists_range.choose_spec a v hv).covariance w)

/-- **The field on every ball can be restored by short vectors.** Around each vertex `v`, the shift `h v` makes up for any change
of the Gaussians by at most `u`, and all these shifts together are at most `√Λ` times as long as `u`. -/
theorem exists_restoring [Fintype V] (G : CubicGraph V) (u : Fin K.n × V → ℝ) (u0 : ∀ k, 0 ≤ u k) :
    ∃ h : V → Fin K.n × K.range → ℝ, ∑ v, h v ⬝ᵥ h v ≤ Λ * (u ⬝ᵥ u) ∧
      ∀ v (s : ℝ) (δ : Fin K.n × K.range → ℝ), 0 ≤ s → (∀ k, |δ k| ≤ s * u (k.1, onVertices (G.unroll (v, 0)) k.2)) →
        ∀ w ∈ treeBall R, 0 ≤ K.row w ⬝ᵥ (δ + s • h v) := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ a, G.average (K.majorant a) fun w => u (a, w) := ⟨_, rfl⟩
  -- The field moves by at most `y`.
  have moves (v : V) (s : ℝ) (δ : Fin K.n × TreeVertex → ℝ)
      (small : ∀ a w, |δ (a, w)| ≤ s * u (a, onVertices (G.unroll (v, 0)) w)) (w : TreeVertex) :
      |K.field tree δ w| ≤ s * y (onVertices (G.unroll (v, 0)) w) := by
    rw [hy, Finset.sum_apply, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (K.majorizes a _ _ (small a) w).trans_eq ?_)
    exact ((G.isCover_unroll (v, 0)).average_comp _ (s • fun w => u (a, w)) w).trans (by rw [map_smul]; rfl)
  have y0 (v : V) : 0 ≤ y v := by
    simpa [onVertices] using (abs_nonneg _).trans (moves v 1 0 (fun a w => by simpa using u0 _) none)
  choose h price raises using fun v => K.walk.exists_raising K.row_dot_row fun w => y (onVertices (G.unroll (v, 0)) w)
  refine ⟨h, ?_, fun v s δ s0 small w mem => ?_⟩
  · have arcs := (sum_le_sum fun v (_ : v ∈ univ) => price v).trans_eq (sum_raisingCost R K.p K.t G y)
    have edges := sum_le_sum fun e (_ : e ∈ univ) => K.edge (y e.1) (y (G.mate e).1) (y0 _) (y0 _)
    rw [sum_add_distrib, ← G.sum_mate fun e => arcCost R K.p K.t (y (G.mate e).1) (y e.1)] at edges
    simp only [G.mate_mate] at edges
    have spectral := G.sum_edge_squares_le K.α_nonneg K.β_nonneg K.spectrum _ hy
    rw [show u ⬝ᵥ u = ∑ a, (fun w => u (a, w)) ⬝ᵥ fun w => u (a, w) from Fintype.sum_prod_type _]
    linarith
  · let δ' (k : Fin K.n × TreeVertex) : ℝ := if mem : k.2 ∈ K.range then δ (k.1, ⟨k.2, mem⟩) else 0
    have moved := moves v s δ' (fun a w => by
      simp only [δ']; split_ifs with mem; exacts [small (a, ⟨w, mem⟩), abs_zero.trans_le (mul_nonneg s0 (u0 _))]) w
    rw [← K.row_dot mem, show (fun k : Fin K.n × K.range => δ' (k.1, k.2)) = δ from funext fun k => dite_eq_left k.2.2] at moved
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.1 moved).1, mul_le_mul_of_nonneg_left (raises v w mem) s0]

end MovingAverage
end ConcreteGap
