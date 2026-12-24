import AverageThreeSum.Graphs.Coppersmith
import AverageThreeSum.Graphs.Reduction
import AverageThreeSum.Models
import AverageThreeSum.Moduli

/-!
# The theorems for graphs (Theorem 3.1 and Section 7)

The proof is carried out once for all `k` that are divisible by three. We run the solver on pieces so small that a
matrix product whose width is the solver's modulus is thin. For triangles this means `N > n P ^ (1 / α)`. Then:

1. Whatever its task is, the solver finds the planted clique (`IsCliqueProblem.findsPlanted`), and so a clique of a
   given weight (`SolverAt.searchesCliques`).
2. A solver modulo `P` is as good as one for vectors (`Searches.of_residues`).
3. Run on many redrawn graphs, it lists all the zeros of a uniform piece (`Searches.listsCliques`).
4. These are subtracted from the total for all the copies of the input (`ListsZeros.solvesCliques`).
5. Integer weights reduce to vectors, and shortest paths to triangles (`SolvesCliques.reliably`).

Steps 3 and 4 are balanced in `Searches.solvesCliques`. The copies use half of the solver's saving, and the small pieces
divide the rest by `1 + 3 ρ / (k α)`.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

variable {cost : Cost} {k : ℕ} {α ρ ξ x τ : ℝ} {P : ℕ → ℕ} [∀ n, NeZero (P n)] {Q R : ℕ → Problem}

section
variable (problem : IsGraphProblem k Q) (parts : 0 < k) (thirds : 3 ∣ k) (pos : 0 < α) (products : ThinProducts α)
  (large : k ≤ ρ) (order : OrderBetween k ρ P) (reads : ξ ≤ k - 2)
include problem parts thirds pos products large order reads

/-- **Theorem 7.2 and Remark 7.8,** for all the worst-case problems. -/
theorem IsGraphProblem.reduces {ι : ℚ} (nonneg : 0 ≤ x) (nonzero : 0 < ι) (fits : ι * (1 + 3 * ρ / (k * α)) < 1)
    (lt : k - ι * (ξ - (k + 1) * x) / 2 < τ) :
    Reduces cost Q τ (fun n => plantedRecovery (cliqueWeight (ZMod (P n)) k n)) (k - ξ) x ι := by
  have : Fact (2 ≤ k) := ⟨by omega⟩
  have three : (3 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd parts thirds
  rcases lt_or_ge (k : ℝ) τ with slow | fast
  · obtain ⟨_, _, _⟩ := cost.exists_model
    exact (solvesCliques_exhaustive.reliably problem cost (by linarith) slow).reduces
  obtain ⟨h, thirds⟩ := thirds
  have shape : 0 < h * α := mul_pos (Nat.cast_pos.2 (by omega)) pos
  have loss : 0 < ρ / (h * α) := div_pos (by linarith) shape
  rw [show 3 * ρ / (k * α) = ρ / (h * α) by rw [thirds]; push_cast; field_simp] at fits
  replace nonzero : (0 : ℝ) < ι := by exact_mod_cast nonzero
  have small : (ι : ℝ) < 1 := by linarith [mul_pos nonzero loss]
  have narrow : ι * ρ < α * (h * (1 - ι)) := by
    have fits' : ι * ρ / (h * α) < 1 - ι := by rw [mul_div_assoc]; linarith
    rw [div_lt_iff₀ shape] at fits'
    linarith
  -- Choose the number `N ^ K` of copies.
  obtain ⟨a, above, below⟩ := exists_between lt
  obtain ⟨K, enough, afforded⟩ := exists_between (sub_lt_comm.1 above)
  have saves : 0 < K := by linarith
  have saving : 2 * K < ι * (ξ - (k + 1) * x) := by linarith
  -- The solver reads its graph, so the reduction has time to read its own.
  have quadratic : 2 * ι ≤ ι * (k - ξ) := by linarith [mul_le_mul_of_nonneg_left reads nonzero.le]
  have reading : 2 ≤ a := by
    have : 0 ≤ ι * ((k + 1) * x) := by positivity
    linarith [mul_le_mul_of_nonneg_left small.le (show (0 : ℝ) ≤ k - 2 by linarith)]
  -- Calling the solver costs a little of its speed and of its success.
  obtain ⟨δ, _, room⟩ := exists_pos_mul_lt (sub_pos.2 saving) (k + 2)
  refine order.reduces ι ⟨nonzero, small⟩ ⟨by linarith, by linarith, nonneg⟩ fun good n _ _ _ size modulus solver => ?_
  have planted := solver (ι * (k - ξ) + δ) (by linarith) (ι * x + δ) (by linarith)
  have solves : SolvesCliques good k (cliqueField k) a :=
    (planted.searchesCliques size.grows (by linarith)).solvesCliques thirds size small.le (by linarith) modulus
      (by linarith [mul_le_mul_of_nonneg_left large nonzero.le]) narrow ⟨α, pos, products, le_rfl⟩ (by linarith) saves
      reading (by linarith)
  exact solves.reliably problem cost reading below

/-- **Corollary 7.3 with Remark 7.4,** for all `k`. -/
theorem IsGraphProblem.solvable (random : IsCliqueProblem k P R) (solver : HasWeakSolver cost R (k - ξ))
    (lt : k - ξ / (2 + 6 * ρ / (k * α)) < τ) : Solvable cost Q τ := by
  have : Fact (2 ≤ k) := ⟨by omega⟩
  obtain ⟨δ, slack, room⟩ := exists_pos_mul_lt (sub_pos.2 lt) ((k + 2) / (2 + 6 * ρ / (k * α)))
  have loss : 0 < 1 + 3 * ρ / (k * α) := by
    have : (0 : ℝ) < k := Nat.cast_pos.2 parts
    have : 0 < ρ := by linarith
    positivity
  have twice : 2 + 6 * ρ / (k * α) = 2 * (1 + 3 * ρ / (k * α)) := by ring
  have afforded : k - τ < (ξ - δ - (k + 1) * δ) / 2 / (1 + 3 * ρ / (k * α)) :=
    calc k - τ < ξ / (2 + 6 * ρ / (k * α)) - (k + 2) / (2 + 6 * ρ / (k * α)) * δ := by linarith
      _ = _ := by rw [div_div, ← twice]; ring
  obtain ⟨ι, nonzero, fits, saving⟩ := exists_ratio loss afforded
  exact (problem.reduces (ξ := ξ - δ) parts thirds pos products large order (by linarith) slack.le nonzero fits
    (by linarith)).solvable (by exact_mod_cast nonzero)
    ((random.findsPlanted order.lower solver δ slack).mono (by linarith))

end

/-- For a modulus of about `n ^ k`, the saving is divided by just over `2 + 6 / α`. -/
theorem IsGraphProblem.solvable_with_loss {loss : ℝ} (problem : IsGraphProblem k Q) (products : ThinProducts α)
    (thirds : 3 ∣ k) (order : OrderBetween k k P) (saves : 0 < ξ) (reads : ξ ≤ k - 2) (random : IsCliqueProblem k P R)
    (solver : HasWeakSolver cost R (k - ξ)) (pos : 0 < α := by norm_num) (lt : 2 + 6 / α < loss := by norm_num) :
    Solvable cost Q (k - ξ / loss) := by
  have parts : (0 : ℝ) < k := by linarith
  refine problem.solvable (Nat.cast_pos.1 parts) thirds pos products le_rfl order reads random solver ?_
  rw [mul_comm 6, mul_div_mul_left _ _ parts.ne']
  gcongr

/-! ## The statements -/

/-- **Theorem 3.1.** -/
theorem shortest_paths : ShortestPaths := fun products _ _ pos reads solver c =>
  (IsGraphProblem.shortestPaths c).solvable_with_loss products dvd_rfl (orderBetween_pow 3) pos
    (reads.trans (by norm_num)) .search solver

theorem shortest_paths_outright : ShortestPathsOutright := fun _ _ pos reads solver c =>
  (IsGraphProblem.shortestPaths c).solvable_with_loss some_thin_products dvd_rfl (orderBetween_pow 3) pos
    (reads.trans (by norm_num)) .search solver

private theorem loss_three (ρ α : ℝ) : 6 * ρ / ((3 : ℕ) * α) = 2 * ρ / α := by push_cast; ring

/-- **Theorem 7.2.** -/
theorem planted_triangles : PlantedTriangles :=
  fun _ α ρ _ _ _ _ _ _ pos products large order reads nonneg nonzero fits lt c =>
    (IsGraphProblem.allEdgesTriangle c).reduces three_pos dvd_rfl pos products large order (reads.trans (by norm_num))
      nonneg nonzero (by rwa [show 3 * ρ / ((3 : ℕ) * α) = ρ / α by push_cast; ring]) (by push_cast; linarith)

/-- **Corollary 7.3 with Remark 7.4.** -/
theorem triangles : Triangles := fun cost _ _ _ τ _ _ pos products large order reads _ random solver lt c =>
  have solvable {Q : ℕ → Problem} (problem : IsGraphProblem 3 Q) : Solvable cost Q τ :=
    problem.solvable three_pos dvd_rfl pos products large order (reads.trans (by norm_num)) random solver
      (by rw [loss_three]; exact lt)
  ⟨solvable (.allEdgesTriangle c), solvable (.shortestPaths c)⟩

/-- **Remark 7.8.** -/
theorem planted_cliques : PlantedCliques :=
  fun _ k _ _ _ _ _ _ _ _ parts thirds pos products large order reads nonneg nonzero fits lt c =>
    (IsGraphProblem.zeroWeightClique k c).reduces parts thirds pos products large order reads nonneg nonzero fits lt

/-- **Remark 7.8,** last sentence. -/
theorem cliques : Cliques := fun _ k _ _ _ _ _ parts thirds pos products order reads _ random solver lt c =>
  (IsGraphProblem.zeroWeightClique k c).solvable parts thirds pos products le_rfl order reads random solver
    (by rwa [mul_comm 6, mul_div_mul_left _ _ (Nat.cast_pos.2 parts).ne'])

/-- Its example, `τ = k - ξ / 21`. -/
theorem cliques_example (products : ThinProducts 0.321) (thirds : 3 ∣ k) (order : OrderBetween k k P) (saves : 0 < ξ)
    (reads : ξ ≤ k - 2) (random : IsCliqueProblem k P R) (solver : HasWeakSolver cost R (k - ξ)) (c : ℕ) :
    Solvable cost (zeroWeightClique k c) (k - ξ / 21) :=
  (IsGraphProblem.zeroWeightClique k c).solvable_with_loss products thirds order saves reads random solver

end AverageThreeSum
