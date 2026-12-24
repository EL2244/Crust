import Bisection.Wave
import Shared.Algebra.Graphs.CubicExpanders

/-! # Tests of the definitions -/

open Finset

namespace Bisection

/-! ## The constant cannot be zero

Expanders have no small bisections. Since the tree is the worst case, no local rule has a small cut probability and a
small bias at once. -/

theorem wide_graphs_exist : WideGraphsExist := by
  obtain ⟨k, hk, γ, hγ, expanders⟩ := Multigraph.exists_cubic_expanders
  refine ⟨γ / 8, by linarith, fun N₀ => ?_⟩
  obtain ⟨G, simple, cubic, -, expands⟩ := expanders (N₀ + 1)
  have large : N₀ + 1 ≤ k * (N₀ + 1) := Nat.le_mul_of_pos_left _ hk
  refine ⟨_, _, G, by omega, simple, cubic, ?_⟩
  rintro ⟨S, half, narrow⟩
  have wide := expands S half.le
  rw [Fintype.card_fin] at half
  have size : ((2 * (k * (N₀ + 1)) : ℕ) : ℝ) = 2 * #S := by exact_mod_cast half.symm
  have nonempty : (0 : ℝ) < #S := by exact_mod_cast (by omega : 0 < #S)
  rw [size] at narrow
  linarith [mul_pos hγ nonempty]

theorem no_free_rule : NoFreeRule := by
  obtain ⟨c, hc, wide⟩ := wide_graphs_exist
  refine ⟨c, hc, fun R col rule => not_lt.1 fun beats => ?_⟩
  obtain ⟨N₀, narrow⟩ := tree_is_worst_case R col rule c beats
  obtain ⟨N, M, G, large, -, cubic, none⟩ := wide N₀
  exact none (by simpa using narrow _ _ G cubic (by simpa using large))

/-! ## Three small graphs -/

/-- The complete graph on four vertices. -/
def completeFour : Multigraph (Fin 4) (Fin 6) := ⟨![0, 0, 0, 1, 1, 2], ![1, 2, 3, 2, 3, 3]⟩

/-- Two vertices, joined by three parallel edges. -/
def tripleEdge : Multigraph (Fin 2) (Fin 3) := ⟨![0, 0, 0], ![1, 1, 1]⟩

/-- Two vertices with a loop at each, joined by an edge. -/
def dumbbell : Multigraph (Fin 2) (Fin 3) := ⟨![0, 0, 1], ![0, 1, 1]⟩

/-- These graphs are cubic, and their bisection widths are 4, 3 and 1. On the first two, Lemma 6.3 for the empty set is
exact. -/
theorem small_widths :
    (completeFour.IsRegularOfDegree 3 ∧ ∀ k, HasBisection completeFour k ↔ 4 ≤ k) ∧
    (tripleEdge.IsRegularOfDegree 3 ∧ ∀ k, HasBisection tripleEdge k ↔ 3 ≤ k) ∧
    (dumbbell.IsRegularOfDegree 3 ∧ ∀ k, HasBisection dumbbell k ↔ 1 ≤ k) := by
  have width {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (w : ℕ) (half : ∃ S : Finset (Fin n), 2 * #S = n)
      (cuts : ∀ S : Finset (Fin n), 2 * #S = n → (∑ e, if G.tail e ∈ S ↔ G.head e ∉ S then 1 else 0) = w) (k : ℝ) :
      HasBisection G k ↔ w ≤ k := by
    simp only [HasBisection, G.card_cut, Fintype.card_fin]
    exact ⟨fun ⟨S, even, le⟩ => cuts S even ▸ le, fun le => half.imp fun S even => ⟨even, cuts S even ▸ le⟩⟩
  simp only [Multigraph.IsRegularOfDegree, Multigraph.degree_eq]
  exact ⟨⟨by decide, mod_cast width _ 4 (by decide) (by decide)⟩,
    ⟨by decide, mod_cast width _ 3 (by decide) (by decide)⟩, by decide, mod_cast width _ 1 (by decide) (by decide)⟩

/-! ## What a local rule may and may not do -/

/-- A constant rule is local and cuts nothing, but its bias is one half. -/
theorem constant_rule :
    IsLocalRule 0 (fun _ _ => true) ∧ cutProbability (fun _ _ => true) = 0 ∧ bias (fun _ _ => true) = 1 / 2 :=
  ⟨⟨measurable_const, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, by simp [cutProbability],
    by norm_num [bias, redProbability]⟩

open Classical in
/-- The neighbors of `root` copy its random color, and all other vertices are red. -/
noncomputable def copyRoot : Rule := fun Z v => if tree.dist v root ≤ 1 then lyonsRule 0 Z root else true

/-- Without the symmetry in the definition of a local rule, a balanced cut would be free: this rule has the other two
properties, with no bias at `root` and no cut on the edge to `root'`. -/
theorem symmetry_is_needed : Measurable copyRoot ∧ (∀ v, DependsOn (copyRoot · v) {s | tree.dist v s.owner ≤ 1}) ∧
    cutProbability copyRoot = 0 ∧ bias copyRoot = 0 ∧ ∀ R, ¬IsLocalRule R copyRoot := by
  have rule := isLocalRule_lyonsRule 0
  have uncut : cutProbability copyRoot = 0 := by simp [cutProbability, copyRoot, root'_eq]
  have even : bias copyRoot = 0 := by simpa [bias, redProbability, copyRoot] using bias_lyonsRule 0
  refine ⟨Measurable.of_eval fun v => ?_, fun v Z Z' same => ?_, uncut, even, fun R isLocal => ?_⟩
  · by_cases near : tree.dist v root ≤ 1 <;> simp only [copyRoot, near, ite_true, ite_false]
    exacts [rule.measurable.eval, measurable_const]
  · by_cases near : tree.dist v root ≤ 1 <;> simp only [copyRoot, near, ite_true, ite_false]
    refine rule.dependsOn root fun s here => same s ?_
    rwa [Set.mem_ofPred_eq, ← Vertex.dist_eq_zero.1 (Nat.le_zero.1 here)]
  · obtain ⟨c, positive, bound⟩ := no_free_rule
    linarith [bound R _ isLocal]

/-- The radius counts: a rule that reads a variable at distance `R + 1` does not have the radius `R`. -/
theorem radius_is_needed (R : ℕ) : ¬IsLocalRule R (lyonsRule (R + 1)) := by
  classical
  obtain ⟨w, far⟩ := card_pos.1 ((root.card_level 0 R).symm ▸ Nat.two_pow_pos R)
  replace far := (Vertex.mem_level.1 far).1
  intro rule
  have same := rule.dependsOn root (x := 0) (y := fun s => if s = .vertex w then -1 else 0) fun s near => by
    rw [ite_eq_right (by rintro rfl; exact absurd (far ▸ near : R + 1 ≤ R) (by omega)), Pi.zero_apply]
  have positive : 0 < √2 ^ (R + 1) := by positivity
  simp [lyonsRule, wave_eq_sum _ (Subset.refl _), far, waveWeight] at same
  linarith

/-! ## Stars and pairs -/

variable {c : Vertex → Bool} {K : Set Vertex} {u : Vertex}

/-- At each vertex of a star or pair `K`, as many of the edges that leave `K` are cut as are uncut. So `K` can change
its color without changing the size of the cut. -/
theorem IsCluster.half_cut (cluster : IsCluster c K) (hu : u ∈ K) :
    {w | tree.Adj u w ∧ w ∉ K ∧ c w ≠ c u}.ncard = {w | tree.Adj u w ∧ w ∉ K ∧ c w = c u}.ncard := by
  classical
  rw [ncard_neighbors u fun w => w ∉ K ∧ c w ≠ c u, ncard_neighbors u fun w => w ∉ K ∧ c w = c u]
  have boundary (i) (h : IsBoundary c u) (same : c (u.step i) = c u) (inside : ∀ j, u.step j ∈ K ↔ j = i) :
      #{j | u.step j ∉ K ∧ c (u.step j) ≠ c u} = #{j | u.step j ∉ K ∧ c (u.step j) = c u} := by
    obtain ⟨_, ⟨adj, differ⟩, unique⟩ := h
    obtain ⟨k, rfl⟩ := adj_iff_step.1 adj
    have alike (j) : c (u.step j) = c u ↔ j ≠ k :=
      ⟨fun h e => differ (e ▸ h), fun h => by_contra fun ne => h (u.step_injective (unique _ ⟨u.adj_step j, ne⟩))⟩
    have count : ∀ i k : Fin 3, i ≠ k → #{j | ¬j = i ∧ ¬j ≠ k} = #{j | ¬j = i ∧ j ≠ k} := by decide
    simpa only [inside, ne_eq, alike] using count i k ((alike i).1 same)
  cases cluster with
  | @pair a b adj same ha hb =>
    rcases hu with rfl | rfl
    · obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
      exact boundary i ha same.symm (by simp)
    · obtain ⟨i, rfl⟩ := adj_iff_step.1 adj.symm
      exact boundary i hb same (by simp)
  | @star v center =>
    rcases hu with rfl | adj
    · simp [starAt, u.adj_step]
    · obtain ⟨i, rfl⟩ := adj_iff_step.1 adj.symm
      refine boundary i (center u adj).2 (center u adj).1.symm fun j => ?_
      have apart : ¬tree.Adj (u.step i) (u.step j) := fun h => by
        have := tree.dist_eq_one_iff_adj.2 h
        rw [Vertex.step_dist_step] at this
        split at this <;> omega
      simp [starAt, apart]

/-- A coloring with one color has no stars or pairs. -/
theorem not_isCluster_const (b : Bool) (K : Set Vertex) : ¬IsCluster (fun _ => b) K := by
  rintro (⟨-, -, ⟨_, ⟨-, differ⟩, -⟩, -⟩ | center)
  · exact differ rfl
  · obtain ⟨_, ⟨-, differ⟩, -⟩ := (center _ (Vertex.adj_step _ 0)).2
    exact differ rfl

end Bisection
