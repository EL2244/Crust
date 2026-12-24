import ConcreteGap.Cut.Field.Distance
import Shared.LinearAlgebra.VectorNorm

/-!
# The price of raising the field on a ball

How short can a shift of the Gaussians be, if it is to raise the field by at least `y w` at every vertex `w` of a ball? By duality
this is a question about non-negative combinations of the values of the field. For those, the field may be replaced by one
with smaller covariances: a random walk from the center outwards, whose step to depth `d` has variance `t d`, scaled by `p d`.
A random walk is raised step by step.
-/

noncomputable section
namespace ConcreteGap
open Finset Matrix CubicGraph

variable {ι : Type} [Fintype ι]

/-- Duality for the shortest vector that satisfies some linear inequalities. -/
theorem exists_short_solution {W : Type} [Fintype W] [Nonempty W] (row : W → ι → ℝ) (y : W → ℝ) {r : ℝ} (r0 : 0 ≤ r)
    (dual : ∀ q : W → ℝ, (∀ w, 0 ≤ q w) → ∑ w, q w * y w ≤ r * l2Norm (∑ w, q w • row w)) :
    ∃ h : ι → ℝ, l2Norm h ≤ r ∧ ∀ w, y w ≤ row w ⬝ᵥ h := by
  have ball : (EuclideanSpace.equiv ι ℝ).symm ⁻¹' Metric.closedBall 0 r = {h | l2Norm h ≤ r} :=
    Set.ext fun h => by simp [l2Norm_eq_norm_toLp]
  have convex : Convex ℝ {h : ι → ℝ | l2Norm h ≤ r} :=
    ball ▸ (convex_closedBall 0 r).linear_preimage (EuclideanSpace.equiv ι ℝ).symm.toLinearMap
  have compact : IsCompact {h : ι → ℝ | l2Norm h ≤ r} :=
    ball ▸ (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 r)
  -- One player chooses a short vector, and the other a combination of the inequalities that it is to miss.
  obtain ⟨h, short, q, ⟨q0, -⟩, saddle⟩ := Sion.exists_isSaddlePointOn (f := fun h q => q ⬝ᵥ (y - of row *ᵥ h))
    ⟨0, by simpa using r0⟩ convex compact (fun _ _ => (Continuous.lowerSemicontinuous (by fun_prop)).lowerSemicontinuousOn _)
    (fun q _ => ConvexOn.quasiconvexOn ⟨convex, fun _ _ _ _ _ _ _ _ e => by
      simp only [mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      exact le_of_eq (by linear_combination -(q ⬝ᵥ y) * e)⟩)
    (convex_stdSimplex ℝ W) .of_subtype (isCompact_stdSimplex ℝ W)
    (fun _ _ => (Continuous.upperSemicontinuous (by fun_prop)).upperSemicontinuousOn _)
    fun _ _ => ConcaveOn.quasiconcaveOn ⟨convex_stdSimplex ℝ W, fun _ _ _ _ _ _ _ _ _ => by
      simp only [add_dotProduct, smul_dotProduct, le_rfl]⟩
  -- Against any one combination, the best short vector is parallel to it.
  set m := ∑ w, q w • row w
  obtain ⟨h', short', best⟩ : ∃ h : ι → ℝ, l2Norm h ≤ r ∧ m ⬝ᵥ h = r * l2Norm m := by
    rcases (l2Norm_nonneg m).eq_or_lt with zero | pos
    · exact ⟨0, by simpa using r0, by simp [← zero]⟩
    · refine ⟨(r / l2Norm m) • m, ?_, ?_⟩
      · rw [l2Norm_real_smul, abs_of_nonneg (div_nonneg r0 pos.le), div_mul_cancel₀ _ pos.ne']
      · rw [dotProduct_smul, dotProduct_self_eq_l2Norm_sq, smul_eq_mul]; field_simp
  have met : q ⬝ᵥ (y - of row *ᵥ h') ≤ 0 := by
    rw [dotProduct_sub, sub_nonpos, dotProduct_mulVec, vecMul_eq_sum]
    exact (dual q q0).trans best.ge
  classical
  refine ⟨h, short, fun w => sub_nonpos.1 ?_⟩
  exact (single_one_dotProduct w (y - of row *ᵥ h)).ge.trans ((saddle h' short' _ (single_mem_stdSimplex ℝ w)).trans met)

variable (R : ℕ) (p t : ℕ → ℝ)

/-- The price of raising the scaled random walk by `y`. Only the steps that have to go up are paid for. -/
def raisingCost (y : TreeVertex → ℝ) : ℝ :=
  ∑ a ∈ treeBall R, max (treeIncrement (fun w => y w / p (treeDepth w)) a) 0 ^ 2 / t (treeDepth a)

/-- The covariances `cov` are at least those of the scaled random walk. -/
structure DominatesWalk (cov : ℕ → ℝ) : Prop where
  p_pos : ∀ d, 0 < p d
  t_pos : ∀ d, 0 < t d
  le : ∀ i ≤ R + 1, ∀ j ≤ R + 1, ∀ l ≤ min i j, p i * p j * ∑ k ∈ range (l + 1), t k ≤ cov (i + j - 2 * l)

theorem treeIncrement_sum (a : TreeVertex) : treeIncrement (fun w => ∑ k ∈ range (treeDepth w + 1), t k) a = t (treeDepth a) := by
  rcases a with _ | ⟨i, w⟩
  · simp [treeIncrement, treeDepth]
  · induction w using List.reverseRecOn <;> simp [treeIncrement, treeDepth, sum_range_succ]

variable {R p t} in
/-- **The field can be raised at the price for the random walk.** -/
theorem DominatesWalk.exists_raising {cov : ℕ → ℝ} (walk : DominatesWalk R p t cov) {row : TreeVertex → ι → ℝ}
    (rows : ∀ v ∈ treeBall R, ∀ w ∈ treeBall R, row v ⬝ᵥ row w = cov (treeDist v w)) (y : TreeVertex → ℝ) :
    ∃ h : ι → ℝ, h ⬝ᵥ h ≤ raisingCost R p t y ∧ ∀ w ∈ treeBall R, y w ≤ row w ⬝ᵥ h := by
  classical
  have : Nonempty (treeBall R) := ⟨⟨none, mem_treeBall.2 (Nat.zero_le _)⟩⟩
  have cost0 : 0 ≤ raisingCost R p t y := sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (walk.t_pos _).le
  suffices dual : ∀ q : treeBall R → ℝ, (∀ w, 0 ≤ q w) → ∑ w, q w * y w ≤ √(raisingCost R p t y) * l2Norm (∑ w, q w • row w) by
    obtain ⟨h, short, raises⟩ := exists_short_solution (fun w : treeBall R => row w) (fun w => y w) (Real.sqrt_nonneg _) dual
    refine ⟨h, ?_, fun w mem => raises ⟨w, mem⟩⟩
    rw [dotProduct_self_eq_l2Norm_sq, ← Real.sq_sqrt cost0]
    exact pow_le_pow_left₀ (l2Norm_nonneg h) short 2
  intro q q0
  -- `ζ a` is the weight that the combination gives to the step into `a`.
  let ζ (a : TreeVertex) : ℝ := ∑ w : treeBall R, if IsAncestor a w then q w * p (treeDepth w) else 0
  have ζ0 (a : TreeVertex) : 0 ≤ ζ a :=
    sum_nonneg fun w _ => by split_ifs; exacts [mul_nonneg (q0 w) (walk.p_pos _).le, le_rfl]
  have linear : ∑ w, q w * y w = ∑ a ∈ treeBall R, ζ a * treeIncrement (fun w => y w / p (treeDepth w)) a := by
    simp only [ζ, Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_div_cancel₀ (y w) (walk.p_pos (treeDepth w)).ne', ← sum_treeIncrement (fun w => y w / p (treeDepth w)) w.2,
      ← mul_assoc, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by split_ifs <;> ring
  have quadratic : ∑ a ∈ treeBall R, t (treeDepth a) * (ζ a * ζ a) ≤ l2Norm (∑ w, q w • row w) ^ 2 := by
    rw [← dotProduct_self_eq_l2Norm_sq, sum_dotProduct]
    simp only [ζ, sum_mul_sum]
    simp only [Finset.mul_sum, dotProduct_sum]
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    obtain ⟨c, common, cv, cw, distance⟩ := exists_common_ancestor v w
    have le := mul_le_mul_of_nonneg_left (walk.le _ (mem_treeBall.1 v.2) _ (mem_treeBall.1 w.2) _ (le_min cv cw))
      (mul_nonneg (q0 v) (q0 w))
    rw [← distance, Nat.add_sub_cancel, ← rows v v.2 w w.2, ← sum_treeIncrement (fun w => ∑ k ∈ range (treeDepth w + 1), t k)
      (mem_treeBall.2 (cv.trans (mem_treeBall.1 v.2))), Finset.mul_sum, Finset.mul_sum] at le
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (le.trans_eq ?_)
    · rw [treeIncrement_sum]
      by_cases hv : IsAncestor a v <;> by_cases hw : IsAncestor a w <;> simp [← common, hv, hw]
      ring
    · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have cauchy := sum_sq_le_sum_mul_sum_of_sq_le_mul (treeBall R)
    (r := fun a => ζ a * max (treeIncrement (fun w => y w / p (treeDepth w)) a) 0)
    (f := fun a => max (treeIncrement (fun w => y w / p (treeDepth w)) a) 0 ^ 2 / t (treeDepth a))
    (g := fun a => t (treeDepth a) * (ζ a * ζ a)) (fun a _ => div_nonneg (sq_nonneg _) (walk.t_pos _).le)
    (fun a _ => mul_nonneg (walk.t_pos _).le (mul_self_nonneg _)) fun a _ =>
      le_of_eq (by have := walk.t_pos (treeDepth a); field_simp)
  rw [linear, ← Real.sqrt_sq (l2Norm_nonneg (∑ w, q w • row w)), ← Real.sqrt_mul cost0]
  exact (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_max_left _ 0) (ζ0 a)).trans
    (Real.le_sqrt_of_sq_le (cauchy.trans (mul_le_mul_of_nonneg_left quadratic cost0)))

/-- What an arc contributes to the prices at all vertices, if `y` has the values `s` and `s'` at its ends. -/
def arcCost (s s' : ℝ) : ℝ :=
  max (s / p 0) 0 ^ 2 / t 0 / 3 + ∑ d ∈ range (R + 1), 2 ^ d * (max (s' / p (d + 1) - s / p d) 0 ^ 2 / t (d + 1))

/-- Each arc of a cubic graph ends exactly `2 ^ d` walks of length `d + 1` that never turn back. -/
theorem sum_raisingCost {V : Type} [Fintype V] (G : CubicGraph V) (y : V → ℝ) :
    ∑ v, raisingCost R p t (fun w => y (onVertices (G.unroll (v, 0)) w)) =
      ∑ h : V × Fin 3, arcCost R p t (y h.1) (y (G.mate h).1) := by
  let price (d : ℕ) (h : V × Fin 3) : ℝ := max (y h.1 / p (d + 1) - y (G.mate h).1 / p d) 0 ^ 2 / t (d + 1)
  have term (v : V) (i : Fin 3) (w : List Bool) :
      max (treeIncrement (fun w => y (onVertices (G.unroll (v, 0)) w) / p (treeDepth w)) (some (i, w))) 0 ^ 2 /
        t (treeDepth (some (i, w))) = price w.length (G.walk (G.mate (v, i)) w) := by
    have depth : treeDepth (tree.mate (some (i, w), 0)).1 = w.length := by
      induction w using List.reverseRecOn <;> simp [treeDepth]
    have cover := G.isCover_unroll (v, 0)
    rw [treeIncrement, depth, cover.onVertices_fst, cover.map_mate]
    simp [price, onVertices, unroll_some, treeDepth]
  have walks : ∑ v, ∑ i, ∑ w ∈ shortWords R, price w.length (G.walk (G.mate (v, i)) w) =
      ∑ h, ∑ d ∈ range (R + 1), 2 ^ d * price d (G.mate h) := by
    rw [← Fintype.sum_prod_type' fun v i => ∑ w ∈ shortWords R, price w.length (G.walk (G.mate (v, i)) w), sum_comm,
      sum_congr rfl fun w _ =>
        ((G.sum_mate fun h => price w.length (G.walk h w)).trans (G.sum_walk w _)).trans (G.sum_mate _).symm,
      sum_comm]
    exact sum_congr rfl fun h _ => sum_shortWords_length R fun d => price d (G.mate h)
  simp only [raisingCost, sum_treeBall, term, arcCost, sum_add_distrib, walks]
  congr 1
  · simp [Fintype.sum_prod_type, treeIncrement, treeDepth, onVertices, mul_div_cancel₀]
  · simp only [price, G.mate_mate]

end ConcreteGap
