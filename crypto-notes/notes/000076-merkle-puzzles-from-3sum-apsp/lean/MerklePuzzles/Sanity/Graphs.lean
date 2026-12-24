import MerklePuzzles.Cost.Calls
import MerklePuzzles.Graphs.Cuts
import MerklePuzzles.Graphs.Paths
import MerklePuzzles.Models.BothModels
import MerklePuzzles.Sanity.CanFail

/-!
# The problems on graphs are the intended ones

Exhaustive search solves them at the textbook exponents, in both models. So each has a correct answer that fits into
its type. For shortest paths this answer is unique, a small example has the expected one, and programs need quadratic
time.
-/

noncomputable section
namespace MerklePuzzles
open Filter

/-! ## Exhaustive search -/

theorem cliqueWeight_three {n W : ℕ} (w : Weights 3 n W) (x y z : Fin n) :
    cliqueWeight w ![x, y, z] = w 0 1 x y + w 0 2 x z + w 1 2 y z := by
  simp [cliqueWeight, pairSum, Fin.sum_univ_three]

section
variable [Scale] [Model] {v : ℕ → ℕ} {ρ : ℝ} [Param v] [vertices : Grows v ρ]

/-- Try all third vertices for each edge. -/
theorem findsTriangles_cubic : FindsTriangles v ⊤ (3 * ρ) := by
  intro W _
  have := vertices.nonneg
  have tests : Fast (3 * ρ) fun N (w : Weights 3 (v N) (W N)) (p : Fin (v N) × Fin (v N)) (z : Fin (v N)) =>
      if (w 0 1 p.1 p.2 + w 0 2 p.1 z + w 1 2 p.2 z : ℤ) = 0 then 1 else 0 := .of_local
  have found := (tests.each Fast.total).step fun N _ total (x y : Fin (v N)) => decide (total (x, y) ≠ 0)
  refine found.computes.of_eq fun N w => funext₂ fun x y => ?_
  simp [cliqueWeight_three, Finset.sum_eq_zero_iff]

/-- Try all cliques. -/
theorem findsCliques_exhaustive {k : ℕ} (two : 2 ≤ k) : FindsCliques k v ⊤ (k * ρ) := by
  intro W _
  have := vertices.nonneg
  have : 2 * ρ ≤ k * ρ := by gcongr; exact_mod_cast two
  -- Shifted by `W`, the weights are natural numbers.
  have tests : Fast (k * ρ) fun N (w : Weights k (v N) (W N)) (p : Fin k → Fin (v N)) =>
      if ∑ t : Pair k, (w t.val.1 t.val.2 (p t.val.1) (p t.val.2) + W N : ℤ).toNat = ∑ _t : Pair k, W N then 1 else 0 :=
    .of_local
  have found := ((Fast.total.mono (b := k * ρ)).comp tests).step fun _ _ total => decide (total ≠ 0)
  refine found.computes.of_eq fun N w => decide_eq_decide.2 ?_
  simp only [Ne, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff, ite_eq_right_iff, one_ne_zero, imp_false,
    not_forall, not_not]
  refine exists_congr fun p => ?_
  have shift (z : Bounded (W N)) : ((z + W N : ℤ).toNat : ℤ) = z + W N :=
    Int.toNat_of_nonneg (by have := abs_le.1 z.2; omega)
  rw [cliqueWeight, pairSum_eq_sum, ← Nat.cast_inj (R := ℤ), Nat.cast_sum, Nat.cast_sum]
  simp only [shift, Finset.sum_add_distrib, add_eq_right]

end

/-- For every `τ > 3`, circuits of size `n ^ τ` and a program of time `n ^ τ` solve each problem of Theorem 12.3. -/
theorem triangleProblems_textbook {τ : ℝ} (lt : 3 < τ) : ∀ P ∈ triangleProblems,
    ∃ A : ∀ N, (P N).Input → Law (P N).Output,
      Explicit id A (fun N => (N : ℝ) ^ τ) ∧ ∀ᶠ N in atTop, (P N).SolvedBy (A N) := fun P problem => by
  let _ := Scale.polynomial
  let _ := circuitsAndPrograms
  have := Grows.length
  obtain ⟨input, output, A, realized, solves⟩ :=
    triangles_solvable (a := 3 * 1) (by norm_num) (findsCliques_exhaustive (by decide)) findsTriangles_cubic P problem
  exact ⟨A, realized.explicit input output (by linarith), solves.filter_mono (le_inf le_top le_rfl)⟩

/-- For every `τ > k`, the cost `n ^ τ` suffices for the problem of Theorem 12.4. -/
theorem zeroWeightClique_textbook {k : ℕ} (two : 2 ≤ k) (c : ℕ) {τ : ℝ} (lt : k < τ) :
    ∃ A : ∀ N, (zeroWeightClique k c N).Input → Law (zeroWeightClique k c N).Output,
      Explicit id A (fun N => (N : ℝ) ^ τ) ∧ ∀ᶠ N in atTop, (zeroWeightClique k c N).SolvedBy (A N) := by
  let _ := Scale.polynomial
  let _ := circuitsAndPrograms
  have := Grows.length
  obtain ⟨input, output, A, realized, solves⟩ :=
    cliques_solvable (a := k * 1) (by exact_mod_cast (by omega : 2 ≤ k * 1)) (findsCliques_exhaustive two) _ ⟨c, rfl⟩
  exact ⟨A, realized.explicit input output (by linarith), solves.filter_mono (le_inf le_top le_rfl)⟩

/-- For every `γ > 1`, the cost `2 ^ (γ N)` suffices for each problem of Theorem 12.5. -/
theorem cutProblems_textbook {γ : ℝ} (lt : 1 < γ) : ∀ P ∈ cutProblems,
    ∃ A : ∀ N, (P N).Input → Law (P N).Output,
      Explicit (2 ^ ·) A (fun N => ((2 ^ N : ℕ) : ℝ) ^ γ) ∧ ∀ᶠ N in atTop, (P N).SolvedBy (A N) := fun P problem => by
  let _ := Scale.exponential
  let _ := circuitsAndPrograms
  have := grows_cutVertices (fun _ => rfl) 3
  have := param_cutVertices (fun _ => rfl) 3
  have cliques : FindsCliques 3 (fun N => cutVertices 3 N) atTop ((3 : ℕ) * (1 / (3 : ℕ))) := fun W _ =>
    let ⟨A, ε, samples, small, correct⟩ := findsCliques_exhaustive (v := fun N => cutVertices 3 N) (by decide) W
    ⟨A, ε, samples, small, correct.filter_mono le_top⟩
  obtain ⟨input, output, A, realized, solves⟩ :=
    cuts_solvable (fun _ => rfl) le_rfl (k := 3) (by norm_num) (by norm_num) cliques P problem
  exact ⟨A, realized.explicit input output (by norm_num; linarith), solves.filter_mono (le_inf le_rfl le_rfl)⟩

/-! ## Shortest paths -/

/-- No graph has two correct matrices of distances. -/
theorem shortestPaths_unique {c n : ℕ} {G : WeightedDigraph n (n ^ c)}
    {d d' : Fin n → Fin n → Option (Bounded (n * n ^ c))} (h : (shortestPaths c n).correct G d)
    (h' : (shortestPaths c n).correct G d') : d = d' := by
  funext u v
  have one := h u v
  have other := h' u v
  rcases hd : d u v with _ | a <;> rcases hd' : d' u v with _ | b <;> simp only [hd, hd'] at one other
  · rfl
  · exact absurd other.1 (one _)
  · exact absurd one.1 (other _)
  · exact congrArg some (Subtype.ext (one.unique other))

/-- Two vertices, and an edge of weight `-1` from the first to the second. -/
def oneEdge : WeightedDigraph 2 (2 ^ 1) := fun u v => if u = 0 ∧ v = 1 then some ⟨-1, by decide⟩ else none

theorem walk_oneEdge {u v : Fin 2} {d : ℤ} : Walk oneEdge u v d ↔ (u = v ∧ d = 0) ∨ (u = 0 ∧ v = 1 ∧ d = -1) := by
  constructor
  · intro h
    induction h with
    | nil => exact .inl ⟨rfl, rfl⟩
    | step _ edge ih =>
      unfold oneEdge at edge
      split_ifs at edge with ends
      obtain ⟨rfl, rfl⟩ := ends
      cases edge
      rcases ih with ⟨rfl, rfl⟩ | ⟨-, wrong, -⟩
      · exact .inr ⟨rfl, rfl, rfl⟩
      · cases wrong
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact .nil
    · simpa using Walk.step (G := oneEdge) (u := 0) (v := 1) (w := ⟨-1, by decide⟩) .nil rfl

/-- This graph is a valid input, with the distances one expects. A loop of weight `-1` is not a valid input. -/
theorem shortestPaths_example :
    (shortestPaths 1 2).valid oneEdge ∧
    (shortestPaths 1 2).correct oneEdge
      ![![some ⟨0, by decide⟩, some ⟨-1, by decide⟩], ![none, some ⟨0, by decide⟩]] ∧
    ¬ (shortestPaths 1 1).valid fun _ _ => some ⟨-1, by decide⟩ := by
  refine ⟨fun u d h => ?_, fun u v => ?_, fun valid => ?_⟩
  · rcases walk_oneEdge.1 h with ⟨-, rfl⟩ | ⟨rfl, wrong, -⟩
    exacts [le_rfl, by cases wrong]
  · fin_cases u <;> fin_cases v <;> simp [IsLeast, lowerBounds, walk_oneEdge]
  · exact absurd (valid 0 _ (.step (w := ⟨-1, by decide⟩) .nil rfl)) (by decide)

/-- Below the exponent 2 the assumption on programs holds, since the answer has more than `n²` bits. -/
theorem shortestPaths_hard_below_two (c : ℕ) {τ : ℝ} (lt : τ < 2)
    (A : ∀ N, (shortestPaths c N).Input → Law (shortestPaths c N).Output) : ¬ InTime id A fun N => (N : ℝ) ^ τ := by
  intro time
  obtain ⟨N, short, (small : 2 * (N : ℝ) ^ τ ≤ (N : ℝ) ^ (2 : ℝ)), pos⟩ := (time.length_le.and
    ((@eventually_mul_rpow_le .polynomial _ _ 2 lt).and (eventually_gt_atTop 0))).exists
  have short : N * (N * (1 + (2 * (N * N ^ c)).size)) ≤ ⌊(N : ℝ) ^ τ⌋₊ := short ⟨fun _ _ => none⟩
  have floor := Nat.floor_le (show 0 ≤ (N : ℝ) ^ τ by positivity)
  have square : ((N * N : ℕ) : ℝ) ≤ ⌊(N : ℝ) ^ τ⌋₊ := Nat.cast_le.2 (le_trans (by nlinarith) short)
  have : (0 : ℝ) < N := Nat.cast_pos.2 pos
  rw [Real.rpow_two] at small
  push_cast at square
  nlinarith

end MerklePuzzles
