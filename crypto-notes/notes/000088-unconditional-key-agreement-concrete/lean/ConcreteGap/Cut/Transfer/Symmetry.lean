import ConcreteGap.Cut.Field.MovingAverage
import ConcreteGap.Cut.Transfer.Votes

/-!
# The rule looks the same from everywhere

With a moving average as its field, the rule makes sense on every cubic graph, and commutes with covering maps. An automorphism
of the tree only renames the Gaussians. So the three edges at the center are alike, and after symmetrization the two ends of an
edge of a finite graph agree about its color.
-/

noncomputable section
namespace ConcreteGap.MovingAverage
open MeasureTheory Matrix Gaussian CubicGraph

variable {F : MarkovField} {R : ℕ} {Λ : ℝ} (K : MovingAverage F R Λ) (rule : MonotoneRule R) {V W : Type}

/-- The names of the Gaussians on a graph: some at each vertex, and one at each half-edge. -/
abbrev Names (V : Type) : Type := Fin K.n × V ⊕ V × Fin 3

/-- What a covering map does to the names. -/
def rename (φ : V × Fin 3 → W × Fin 3) : K.Names V → K.Names W := Sum.map (fun k => (k.1, onVertices φ k.2)) φ

/-- The vote of the branch that is entered through `h`. -/
def branchVote (G : CubicGraph V) (x : K.Names V → ℝ) (h : V × Fin 3) : ℤ :=
  rule.oddVote fun w => K.field G (fun k => x (.inl k)) (G.walk h w).1

/-- The edge of `h` is positive. -/
def Positive (G : CubicGraph V) (x : K.Names V → ℝ) (h : V × Fin 3) : Prop :=
  Wins (K.branchVote rule G x (G.mate h) + K.branchVote rule G x h) (x (.inr h) + x (.inr (G.mate h)))

/-- The two halves of an edge have the same sign. -/
theorem positive_mate (G : CubicGraph V) (x : K.Names V → ℝ) (h : V × Fin 3) :
    K.Positive rule G x (G.mate h) ↔ K.Positive rule G x h := by
  rw [Positive, Positive, G.mate_mate, add_comm, add_comm (x _)]

/-- The signs commute with covering maps. -/
theorem positive_cover {G : CubicGraph V} {H : CubicGraph W} {φ : V × Fin 3 → W × Fin 3} (cover : G.IsCover H φ)
    (x : K.Names W → ℝ) (h : V × Fin 3) : K.Positive rule G (fun k => x (K.rename φ k)) h ↔ K.Positive rule H x (φ h) := by
  have field (v : V) : K.field G (fun k => x (K.rename φ (.inl k))) v = K.field H (fun k => x (.inl k)) (onVertices φ v) :=
    Finset.sum_congr rfl fun a _ => cover.average_comp _ (fun w => x (.inl (a, w))) v
  simp only [Positive, branchVote, field, cover.onVertices_fst, cover.map_walk, ← cover.map_mate]
  rfl

/-- The finitely many Gaussians on the tree that decide the three edges at the center. -/
abbrev Local : Type := Fin K.n × K.range ⊕ Fin 3 × Bool

/-- Their names. -/
def name : K.Local → K.Names TreeVertex :=
  Sum.map (fun k => (k.1, k.2)) fun k => cond k.2 (tree.mate (none, k.1)) (none, k.1)

theorem name_injective : Function.Injective K.name := by
  refine Function.Injective.sumMap (fun k l e => Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2)) ?_
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;> simp

theorem rename_name_injective (t : TreeVertex × Fin 3) : Function.Injective fun k => K.rename (tree.unroll t) (K.name k) :=
  (Function.Injective.sumMap (fun _ _ e => Prod.ext (Prod.mk.inj e).1 (onVertices_tree_unroll_injective t (Prod.mk.inj e).2))
    (tree_unroll_injective t)).comp K.name_injective

theorem centerEdge_iff (x : K.Names TreeVertex → ℝ) (i : Fin 3) :
    rule.CenterEdge K.row i (fun k => x (K.name k)) ↔ K.Positive rule tree x (none, i) := by
  let Y := K.field tree fun k => x (.inl k)
  have same (w : TreeVertex) (mem : w ∈ treeBall R) : (K.row w ⬝ᵥ fun k => x (K.name (.inl k))) = Y w :=
    K.row_dot mem fun k => x (.inl k)
  have far : farBranch Y i = fun w => Y (tree.walk (tree.mate (none, i)) w).1 := by funext w; simp [farBranch]
  have near : nearBranch Y i = fun w => Y (tree.walk (none, i) w).1 := by
    funext w; rcases w with _ | ⟨_ | _, w⟩ <;> simp [nearBranch, farBranch, Branch.node, walk_cons, step, turn, port]
  rw [MonotoneRule.CenterEdge, rule.votes_congr same, MonotoneRule.votes, far, near]
  rfl

/-- Moving the center to the half-edge `t`. -/
theorem centerEdge_rename (t : TreeVertex × Fin 3) (x : K.Names TreeVertex → ℝ) (i : Fin 3) :
    rule.CenterEdge K.row i (fun k => x (K.rename (tree.unroll t) (K.name k))) ↔ K.Positive rule tree x (turn t i) :=
  (K.centerEdge_iff rule (fun k => x (K.rename (tree.unroll t) k)) i).trans (K.positive_cover rule (tree.isCover_unroll t) x _)

/-- The three pairs of edges at the center are alike. -/
theorem measure_pair (k : Fin 3) :
    (stdGaussian K.Local).real {x | rule.CenterEdge K.row (k + 1) x ∧ rule.CenterEdge K.row (k + 2) x} =
      (stdGaussian K.Local).real {x | rule.CenterEdge K.row 1 x ∧ rule.CenterEdge K.row 2 x} := by
  have measurable (i : Fin 3) := (rule.isFair_centerEdge K.row i).measurable
  refine measure_congr_names ((measurable _).and (measurable _)) ((measurable _).and (measurable _)) K.name_injective
    (K.rename_name_injective (none, k)) fun x => ?_
  rw [centerEdge_rename, centerEdge_rename, centerEdge_iff, centerEdge_iff]
  rfl

/-- Unroll `G` from `v`. A block consists of the Gaussians on the tree that lie above the same Gaussian of `G`. -/
def block (G : CubicGraph V) (v : V) (k : K.Local) : K.Names V := K.rename (G.unroll (v, 0)) (K.name k)

/-- **The tree rolls up:** the symmetrized color of an edge is the same from both of its ends. -/
theorem symmetrize_mate [Fintype V] [DecidableEq V] (G : CubicGraph V) (h : V × Fin 3) :
    symmetrize (K.block G (G.mate h).1) (rule.CenterEdge K.row (G.mate h).2) =
      symmetrize (K.block G h.1) (rule.CenterEdge K.row h.2) := by
  obtain ⟨v, i⟩ := h
  rcases mate : G.mate (v, i) with ⟨v', i'⟩
  obtain ⟨back, left, right⟩ := (by decide : ∀ i : Fin 3, ∃ k, k + i = 0 ∧ i + k = 0) i'
  let t : TreeVertex × Fin 3 := (some (i, []), back)
  have cover := G.isCover_unroll (v, 0)
  have above : G.unroll (v, 0) t = (v', 0) := by rw [unroll_some, turn_mk_zero, walk_nil, mate, turn, right]
  have blocks : K.block G v' = fun k => K.rename (G.unroll (v, 0)) (K.rename (tree.unroll t) (K.name k)) := by
    funext k
    rw [block, ← above]
    rcases K.name k with ⟨a, w⟩ | e
    · exact congrArg (fun u => Sum.inl (a, u))
        ((congrArg Prod.fst (cover.map_unroll t (w, 0))).symm.trans (cover.onVertices_fst _).symm)
    · exact congrArg Sum.inr (cover.map_unroll t e).symm
  dsimp only
  rw [blocks]
  refine symmetrize_congr (rule.isFair_centerEdge K.row i').measurable (rule.isFair_centerEdge K.row i).measurable
    (K.rename_name_injective t) K.name_injective (fun x => ?_) (K.rename (G.unroll (v, 0)))
  rw [centerEdge_rename, centerEdge_iff, ← K.positive_mate rule tree x (none, i), turn, left]
  rfl

/-- **The shifts on the tree.** Around each vertex, `h v` makes up for any change of the Gaussians by at most `u`. -/
theorem exists_shifts [Fintype V] (G : CubicGraph V) (u : K.Names V → ℝ) (u0 : ∀ k, 0 ≤ u k) :
    ∃ h : V → K.Local → ℝ, ∑ v, h v ⬝ᵥ h v ≤ Λ * (u ⬝ᵥ u) ∧ ∀ v (s : ℝ) (x x' : K.Local → ℝ), 0 ≤ s →
      (∀ k, |x' k - x k - s * h v k| ≤ s * u (K.block G v k)) → ∀ i, rule.CenterEdge K.row i x → rule.CenterEdge K.row i x' := by
  obtain ⟨h, price, restores⟩ := K.exists_restoring G (fun k => u (.inl k)) fun _ => u0 _
  refine ⟨fun v => Sum.elim (h v) fun k => u (K.block G v (.inr k)), ?_, fun v s x x' s0 near i wins => Wins.mono wins ?_ ?_⟩
  · have coins : ∑ v, ∑ k, u (K.block G v (.inr k)) * u (K.block G v (.inr k)) = 2 * ∑ e, u (.inr e) * u (.inr e) := by
      rw [two_mul]
      nth_rw 1 [← G.sum_mate fun e => u (.inr e) * u (.inr e)]
      simp [Fintype.sum_prod_type, block, name, rename, unroll_some, Finset.sum_add_distrib]
    have nonneg := mul_le_mul_of_nonneg_right K.two_le (dot_self_nonneg fun e => u (.inr e))
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] at price nonneg ⊢
    linarith
  · refine rule.votes_mono (fun w mem => ?_) i
    rw [← sub_nonneg, ← dotProduct_sub]
    exact (restores v s _ s0 (fun k => near (.inl k)) w mem).trans_eq (congrArg _ (funext fun k => by simp))
  · have up (b : Bool) := (abs_le.1 (near (.inr (i, b)))).1
    simp only [Sum.elim_inr] at up
    linarith [up false, up true]

end ConcreteGap.MovingAverage
