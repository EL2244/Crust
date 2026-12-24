import Tanner.Distance.OneMoreOrder

/-!
# Step 3: all orders

We raise the orders along the vertices of a set `S` one at a time. If `S` induces average degree `μ + ν`, then whatever
the orders are, some vertex of `S` gets help from its neighbours of about `μ + ν` times its own order `j`. Its need
grows only like `D + μ j`. So each vertex costs about `D² / 2 ν` conditions in all, and after that its order rises for
free. As nothing but zero survives all the orders, these conditions are at least as many as the dimension.

The paper prescribes the orders in advance by an eigenvector. Here the next vertex is found by averaging.
-/

namespace Tanner.Stepanov
open Finset Hypergraph Module

/-- Suppose that we can always raise the order at some `w ∈ S` at the cost `C - ν (j w)`, and that nothing is left once
an order reaches `J`. Then at most the area of one triangle for each vertex was there to begin with. -/
theorem le_total_cost {W : Type} [DecidableEq W] {S : Finset W} {dim : (W → ℕ) → ℝ} {C ν : ℝ} {J : ℕ} (hν : 0 < ν)
    (raise : ∀ j, ∃ w ∈ S, dim j ≤ dim (Function.update j w (j w + 1)) + max 0 (C - ν * j w))
    (stop : ∀ j, ∀ w ∈ S, J ≤ j w → dim j = 0) : 2 * ν * dim 0 ≤ #S * max 0 (C + ν) ^ 2 := by
  let area (n : ℕ) : ℝ := max 0 (C + ν - ν * n) ^ 2
  have shrinks (n : ℕ) : area (n + 1) + 2 * ν * max 0 (C - ν * n) ≤ area n := by
    simp only [area, show C + ν - ν * (n + 1 : ℕ) = C - ν * n by push_cast; ring]
    rcases le_total (C - ν * n) 0 with h | h
    · rw [max_eq_left h]; nlinarith [sq_nonneg (max 0 (C + ν - ν * n))]
    · rw [max_eq_right h, max_eq_right (by linarith)]; nlinarith [sq_nonneg ν]
  suffices ∀ j, 2 * ν * dim j ≤ ∑ w ∈ S, area (j w) by simpa [area] using this 0
  intro j
  induction hn : ∑ w ∈ S, (J - j w) using Nat.strong_induction_on generalizing j with | _ n ih
  obtain ⟨w, hw, cost⟩ := raise j
  rcases le_or_gt J (j w) with high | low
  · rw [stop j w hw high, mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have raised {M : Type} [AddCommMonoid M] (f : ℕ → M) :
      ∑ x ∈ S, f (Function.update j w (j w + 1) x) = f (j w + 1) + ∑ x ∈ S.erase w, f (j x) := by
    rw [← add_sum_erase _ _ hw, Function.update_self]
    exact congrArg _ (sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)])
  rw [← add_sum_erase _ _ hw] at hn ⊢
  have rest := ih _ (by omega) _ (raised (J - ·))
  rw [raised] at rest
  nlinarith [shrinks (j w)]

variable {F Ω : Type} [Field F] [Fintype F] [Fintype Ω] {H : Hypergraph F 2 Ω} {S : Set (Fin 2 × Set Ω)}

/-- For any positive weights, some vertex of `S` has neighbours that outweigh it by the average degree of `S`. The
reason is that the two ends of an edge have `x / y + y / x ≥ 2`. -/
theorem exists_helped (hH : H.IsAdditive) (regular : H.IsRegular) (hS : S ⊆ H.vertices) (ne : S.Nonempty) {degree : ℝ}
    (dense : degree * S.ncard ≤ 2 * (H.edgesWithin S).ncard) {x : Fin 2 × Set Ω → ℝ} (pos : ∀ w, 0 < x w) :
    ∃ i ω, H.vertex i ω ∈ S ∧ degree * x (H.vertex i ω) ≤ ∑ t, x (H.vertex i.rev (H.line i ω t)) := by
  classical
  by_contra! little
  let ratio (i : Fin 2) (ω : Ω) : ℝ := if H.vertex i ω ∈ S then x (H.vertex i.rev ω) / x (H.vertex i ω) else 0
  have byEdges : (H.edgesWithin S).ncard * 2 ≤ ∑ i, ∑ ω, ratio i ω := by
    rw [sum_comm, edgesWithin, ncard_setOf, ← sum_boole, sum_mul]
    refine sum_le_sum fun ω _ => ?_
    split_ifs with within
    · simp only [ratio, within, ite_true, Fin.sum_univ_two]
      show 1 * 2 ≤ x (H.vertex 1 ω) / _ + x (H.vertex 0 ω) / _
      rw [div_add_div _ _ (pos _).ne' (pos _).ne', le_div_iff₀ (mul_pos (pos _) (pos _))]
      nlinarith [sq_nonneg (x (H.vertex 0 ω) - x (H.vertex 1 ω))]
    · rw [zero_mul]
      exact sum_nonneg fun i _ => by simp only [ratio]; split; exacts [(div_pos (pos _) (pos _)).le, le_rfl]
  have atVertex (i ω) (mem : H.vertex i ω ∈ S) :
      ∑ t, ratio i (H.line i ω t) < if H.vertex i ω ∈ S then degree else 0 := by
    simpa only [ratio, hH.vertex_line, ite_eq_left mem, ← sum_div, div_lt_iff₀ (pos _)] using little i ω mem
  have weakly (i ω) : ∑ t, ratio i (H.line i ω t) ≤ if H.vertex i ω ∈ S then degree else 0 := by
    by_cases mem : H.vertex i ω ∈ S
    · exact (atVertex i ω mem).le
    · simp [ratio, hH.vertex_line, mem]
  obtain ⟨w, mem⟩ := ne
  obtain ⟨i, ω, rfl⟩ := hS mem
  have byVertices : ∑ i, ∑ ω, ∑ t, ratio i (H.line i ω t) < ∑ i, ∑ ω, if H.vertex i ω ∈ S then degree else 0 :=
    sum_lt_sum (fun i _ => sum_le_sum fun ω _ => weakly i ω)
      ⟨i, mem_univ i, sum_lt_sum (fun ω _ => weakly i ω) ⟨ω, mem_univ ω, atVertex i ω mem⟩⟩
  rw [hH.sum_lines, sum_ite_vertex_mem, volume_eq hH regular hS, Nat.cast_mul, mul_assoc] at byVertices
  have := lt_of_mul_lt_mul_left byVertices (Nat.cast_nonneg _)
  linarith

/-- **Step 3.** If `S` induces average degree `μ + ν`, where `μ` is the slope, then a space of expansions of excess `D`
has dimension at most about `|S| D² / 2 ν`. -/
theorem finrank_le_of_dense (hH : H.IsAdditive) (regular : H.IsRegular) (connected : H.Connected)
    {b : Fin 2 → Fin 2 → ℕ} {μ : ℕ} (hb : ∀ i, b i i.rev = μ) (hS : S ⊆ H.vertices) (ne : S.Nonempty) {ν : ℝ}
    (hν : 0 < ν) (dense : (μ + ν) * S.ncard ≤ 2 * (H.edgesWithin S).ncard)
    {D : ℕ} {V : Submodule F (Ω → MvPowerSeries (Fin 2) F)} [FiniteDimensional F V] (hV : V ≤ expansions H b D) :
    2 * ν * finrank F V ≤ S.ncard * (D + 1 + Fintype.card F + ν) ^ 2 := by
  classical
  obtain ⟨T, rfl⟩ := (H.finite_vertices.subset hS).exists_finset_coe
  obtain ⟨J, stop⟩ := exists_vanishing_eq_bot hV hH connected
  have start : vanishing H V 0 = ⊤ := top_unique fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  have total := le_total_cost (S := T) (dim := fun j => finrank F (vanishing H V j)) (C := D + 1 + Fintype.card F)
    (J := J) hν (fun j => ?raise) fun j w hw high => ?stop
  · rwa [start, finrank_top, max_eq_right (by positivity), ← Set.ncard_coe_finset] at total
  case stop =>
    obtain ⟨i, ω, rfl⟩ := hS hw
    rw [stop j i ω high, finrank_bot, Nat.cast_zero]
  case raise =>
    obtain ⟨i, ω, mem, help⟩ := exists_helped hH regular hS ne dense (x := fun w => j w + 1) fun _ => by positivity
    refine ⟨_, mem, (Nat.cast_le.2 (finrank_vanishing_le hV hH j i ω)).trans ?_⟩
    rw [Nat.cast_add, add_le_add_iff_left, hb]
    rw [sum_add_distrib, ← Nat.cast_sum, sum_const, card_univ, nsmul_eq_mul] at help
    generalize ∑ t, j (H.vertex i.rev (H.line i ω t)) = roots at help ⊢
    rcases le_total (D + μ * j (H.vertex i ω) + 1) roots with free | costly
    · simp [Nat.sub_eq_zero_of_le free]
    · refine le_max_of_le_right ?_
      push_cast [Nat.cast_sub costly]
      linarith [Nat.cast_nonneg (α := ℝ) μ]

end Tanner.Stepanov
