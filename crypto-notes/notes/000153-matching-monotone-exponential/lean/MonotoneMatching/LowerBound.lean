import MonotoneMatching.Statements
import MonotoneMatching.Graph.BlowUp
import MonotoneMatching.Graph.InLogSpace

/-!
# The lower bound for perfect matching

1. The walks of length eight make every torus an expander (`expands_walk`).
2. When the nodes of an expander are replaced by blocks of a suitable constant size, the resulting graph is exponentially hard
   (`blowUp_hard`). This is the heart of the paper.
3. These graphs have one finite description (`exists_blueprint`). It gives graphs of degree three on any number of vertices,
   which are still hard (`hardToSeparate_graph`) and are computable in logarithmic space (`logAdjacency_graph`).
-/

namespace MonotoneMatching

theorem NeedsExponentialSize.mono {ι : ℕ → Type} {Task Task' : ∀ n, MonotoneCircuit (ι n) → Prop} (h : NeedsExponentialSize Task)
    (imp : ∀ n C, Task' n C → Task n C) : NeedsExponentialSize Task' :=
  let ⟨c, hc, n₀, bound⟩ := h
  ⟨c, hc, n₀, fun n hn C hC => bound n hn C (imp n C hC)⟩

/-- The torus has `Ω(n)` points, so a bound that is exponential in its number of points is `2 ^ Ω(n)`. -/
theorem Blueprint.needsExponentialSize (B : Blueprint) {m₀ : ℕ}
    (hard : ∀ q [NeZero q], m₀ ≤ q ^ 2 → HardToSeparate (unionOfPerms (B.perms q)) (2 ^ (2 * q ^ 2))) :
    NeedsExponentialSize fun n C => C.Separates (B.graph n) := by
  have pos : (0 : ℝ) < 2 * B.kinds := by have := B.kinds_pos; positivity
  refine ⟨(2 * B.kinds : ℝ)⁻¹, inv_pos.2 pos, B.kinds + 4 * B.kinds * m₀, fun n hn C separates => ?_⟩
  have linear := (B.side_spec (n := n) (by omega)).2
  have large : m₀ ≤ B.side n ^ 2 := Nat.le_of_mul_le_mul_left (c := 4 * B.kinds) (by omega) (by have := B.kinds_pos; omega)
  have size := B.hardToSeparate_graph (by omega) (hard _ large) C separates
  calc (2 : ℝ) ^ ((2 * B.kinds : ℝ)⁻¹ * n) ≤ 2 ^ ((2 * B.side n ^ 2 : ℕ) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ((inv_mul_le_iff₀ pos).2 ?_)
        exact_mod_cast linear.trans_eq (by ring)
    _ ≤ C.size := by rw [Real.rpow_natCast]; exact_mod_cast size.le

/-- Some graphs of degree three, whose adjacency is decided in logarithmic space, are exponentially hard. -/
theorem exists_hard_graph :
    ∃ Γ : ∀ n, BipartiteGraph (Fin n),
      (∀ n, DegreeAtMost (Γ n) 3) ∧ LogAdjacency Γ ∧ NeedsExponentialSize fun n C => C.Separates (Γ n) := by
  -- The size `t` of the blocks is chosen first, and does not depend on the torus.
  obtain ⟨t, pos, m₀, hard⟩ := blowUp_hard (Fin 8 → Generator)
  have : NeZero t := ⟨pos.ne'⟩
  obtain ⟨B, contains⟩ := exists_blueprint (fun word : Fin 8 → Generator => List.ofFn word) (Fin t)
  refine ⟨B.graph, B.degreeAtMost_graph, B.logAdjacency_graph, B.needsExponentialSize (m₀ := m₀) fun q _ => ?_⟩
  rw [show q ^ 2 = Fintype.card (Torus q) by simp [sq]]
  exact fun large => contains q _ (hard (Torus q) _ (expands_walk q) large)

/-- **Theorem 4.1(a), with degree three.** -/
theorem separation_lower_bound : SeparationLowerBound :=
  let ⟨Γ, degree, adjacency, hard⟩ := exists_hard_graph
  ⟨Γ, ⟨degree, adjacency.logSpace⟩, hard⟩

/-- **Theorem 1.1, second half.** -/
theorem degree_three_lower_bound : DegreeThreeLowerBound :=
  let ⟨Γ, explicit, hard⟩ := separation_lower_bound
  ⟨Γ, explicit, hard.mono fun _ _ decides => decides.separates⟩

/-- **Theorem 1.1, first half.** -/
theorem matching_lower_bound : MatchingLowerBound :=
  let ⟨_, _, hard⟩ := degree_three_lower_bound
  hard.mono fun _ _ decides X _ => decides X

end MonotoneMatching
