import AverageThreeSum.Models.Implements
import AverageThreeSum.Sums.Forms.Decision

/-!
# The other forms of the random problem (Lemma 6.9)

Every solver becomes one for search with a target:

    non-planted search  →  finding the planted triple  →  search with a target
    planted decision    →  decision with a target      →  search with a target
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter Shared

variable [Scale] [Model]

/-- The model can compute in the groups `Γ N`. -/
structure Arithmetic (Γ : ℕ → Type) [∀ N, AddCommGroup (Γ N)] [∀ N, Stored (Γ N)] [∀ N, Numbered (Γ N)]
    [∀ N, Written (Γ N)] : Prop where
  index : Index Γ
  legible : Legible Γ 0
  sub : Local fun N (p : Γ N × Γ N) => p.1 - p.2
  nsmul : Local fun N (p : ℕ × Γ N) => p.1 • p.2

theorem Arithmetic.residues (P : ℕ → ℕ) [Param P] [∀ N, NeZero (P N)] : Arithmetic fun N => ZMod (P N) where
  index := inferInstance
  legible := inferInstance
  sub := by locality
  nsmul := .formula (fun N p => (p.1 : ZMod (P N)) * p.2) fun _ _ => (nsmul_eq_mul ..).symm

theorem Arithmetic.bits (m : ℕ → ℕ) [Param m] [Small m] (poly : Poly fun N => 2 ^ m N) :
    Arithmetic fun N => Fin (m N) → ZMod 2 where
  index := let ⟨_, _⟩ := poly; inferInstance
  legible := .infer
  sub := by locality
  nsmul := .formula (fun N p i => (p.1 : ZMod 2) * p.2 i) fun _ _ => funext fun _ => (nsmul_eq_mul ..).symm

variable {Γ : ℕ → Type} [∀ n, AddCommGroup (Γ n)] [∀ n, Finite (Γ n)] [∀ n, Written (Γ n)] {good : Set ℕ} {n : ℕ → ℕ}
  {ι s x y e : ℝ}

/-- A solver for uniform lists finds the planted triple. Its success is divided by the mean number of solutions. -/
theorem SolverAt.recovery_of_search (h : SolverAt good (fun N => search (tripleSum (Γ N) (n N))) s x) (size : About n ι)
    (pos : 0 < ι) {δ : ℝ} (nonneg : 0 ≤ δ) (sparse : ∀ᶠ N in atTop, density (Triple (n N)) (Γ N) ≤ (n N : ℝ) ^ δ)
    (lt : x + ι * δ < y) : SolverAt good (fun N => plantedRecovery (tripleSum (Γ N) (n N))) s y := by
  obtain ⟨A, T, callable, _, _, solves⟩ := h
  obtain ⟨μ, _, _, bound⟩ := exists_reciprocal size.grows (size.tendsto pos) nonneg (lt_sub_iff_add_lt'.2 lt)
  refine ⟨A, fun N => T N * μ N, callable, inferInstance, .infer, ?_⟩
  filter_upwards [solves, sparse, bound, size.exceeds (.const 1) pos] with N solves sparse bound one mem
  have few : density (Triple (n N)) (Γ N) ≤ μ N := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (Nat.cast_pos.2 one) _)]
      at bound
    exact sparse.trans bound
  have recovers : 0 ≤ (plantedRecovery (tripleSum (Γ N) (n N))).success (A N) :=
    Finset.expect_nonneg fun _ _ => Law.pr_nonneg ..
  calc 1 ≤ T N * (search (tripleSum (Γ N) (n N))).success (A N) := solves mem
    _ = T N * (density (Triple (n N)) (Γ N) * (plantedRecovery (tripleSum (Γ N) (n N))).success (A N)) :=
        congrArg _ ((freeSums_tripleSum ..).findsSolution_unif (A N))
    _ ≤ _ := by rw [Nat.cast_mul, mul_assoc]; gcongr

variable [∀ n, Stored (Γ n)] [∀ n, Numbered (Γ n)] [Param n]

section
variable (group : Arithmetic Γ) (size : About n ι) (reads : ι ≤ s) (ratio : s + 2 * x < e)
include group size reads ratio

theorem SolverAt.of_searchWithTarget {length : ℕ → ℕ}
    (h : SolverAt good (fun N => searchWithTarget (tripleSum (Γ N) (n N)) (length N)) s x) :
    SearchesLists good n Γ e := by
  obtain ⟨A, T, callable, param, chance, solves⟩ := h
  have := group.legible
  have := size.grows
  have := size.grows.nonneg
  exact .single ⟨s, x, ratio.le, .infer, _, T, callable.printsList, param, chance, solves⟩

theorem SolverAt.of_plantedRecovery (h : SolverAt good (fun N => plantedRecovery (tripleSum (Γ N) (n N))) s x) :
    SearchesLists good n Γ e := by
  obtain ⟨A, T, callable, _, _, solves⟩ := h
  obtain ⟨_, legible, _, -⟩ := group
  have := legible.sized
  have := size.grows
  have := size.grows.nonneg
  let list (N : ℕ) (h : Fin (n N) → Γ N) := (A N h).map fun answer => {I | answer = some I}
  have subtracted : Fast s fun N (p : WithTarget (Γ N) (n N) × (Fin (n N) → Bool)) u =>
    if p.2 u then p.1.1 u - p.1.2 else p.1.1 u := Fast.of_local
  have cost : Prints s fun N => subtractAtRandom (list N) := Prints.draw (callable.prints.comp subtracted)
  refine .single ⟨s, x, ratio.le, .infer, _, fun N => 8 * T N, cost, inferInstance, .infer, ?_⟩
  filter_upwards [solves] with N solves mem
  refine (solves mem).trans ?_
  push_cast
  rw [mul_comm 8, mul_assoc, Finset.mul_expect _ _ 8]
  gcongr _ * ?_
  exact Finset.expect_le_expect fun I _ => planted_le_listsTarget (list N) I

variable (large : ∀ᶠ N in atTop, n N * n N ≤ Nat.card (Γ N)) (noticeable : x < ι)
include large noticeable

theorem SolverAt.of_decisionWithTarget (h : SolverAt good (fun N => decisionWithTarget (tripleSum (Γ N) (n N))) s x) :
    SearchesLists good n Γ e := by
  obtain ⟨D, T, callable, _, chance, solves⟩ := h
  obtain ⟨_, legible, sub, -⟩ := group
  have := legible.sized
  have := size.grows
  have := size.grows.nonneg
  exact searchesLists_of_decision sub size large callable.samples reads chance solves noticeable ratio

theorem SolverAt.of_plantedDecision (h : SolverAt good (fun N => plantedDecision (tripleSum (Γ N) (n N))) s x)
    (coprime : ∀ᶠ N in atTop, ¬ 3 ∣ Nat.card (Γ N)) : SearchesLists good n Γ e := by
  obtain ⟨A, T, callable, _, chance, solves⟩ := h
  obtain ⟨_, legible, sub, _⟩ := group
  have := legible.sized
  have := size.grows
  have := size.grows.nonneg
  have : Param fun N => third (Nat.card (Γ N)) :=
    .of_eq (fun N => (1 + 2 * count (Γ N) ^ 2) / 3) fun _ => by rw [natCard_eq_count, third]
  have cost : Samples s fun N => subtractThirds (A N) :=
    callable.samples.call fun N (p : WithTarget (Γ N) (n N)) u => p.1 u - third (Nat.card (Γ N)) • p.2
  refine searchesLists_of_decision sub size large cost reads chance ?_ noticeable ratio
  filter_upwards [solves, coprime] with N solves coprime
  exact fun mem => (solves mem).trans_eq (congrArg _ (success_subtractThirds coprime (A N)).symm)

end

/-- **Lemma 6.9.** A solver of cost `S = n ^ ϑ` and success `p = n ^ (-x)` for any of the problems gives solvers for
search with a target, with nearly the same `S / p²`. -/
theorem IsListProblem.searches {R : ℕ → Problem} {ϑ : ℝ} (problem : IsListProblem Γ R)
    (solver : ∀ s > ι * ϑ, ∀ y > ι * x, SolverAt good (fun N => R (n N)) s y) (linear : 1 ≤ ϑ)
    (range : 0 ≤ x ∧ x ≤ 1 / 2) (large : ExponentAtLeast (fun n => Nat.card (Γ n)) 3) (size : About n ι) (pos : 0 < ι)
    (group : Arithmetic fun N => Γ (n N)) (lt : ι * (ϑ + 2 * x) < e) : SearchesLists good n (fun N => Γ (n N)) e := by
  -- Leave a little room in both exponents.
  obtain ⟨δ, small, _, _⟩ : ∃ δ > 0, 8 * δ ≤ ι ∧ ι * (ϑ + 2 * x) + 8 * δ ≤ e :=
    ⟨min ι (e - ι * (ϑ + 2 * x)) / 8, by grind⟩
  have called := solver (ι * ϑ + δ) (by linarith) (ι * x + 3 * δ) (by linarith)
  have reads : ι ≤ ι * ϑ + δ := by linarith [mul_le_mul_of_nonneg_left linear pos.le]
  have noticeable : ι * x + 3 * δ < ι := by linarith [mul_le_mul_of_nonneg_left range.2 pos.le]
  have ratio : ι * ϑ + δ + 2 * (ι * x + 3 * δ) < e := by linarith
  have long := size.tendsto pos
  have square : ∀ᶠ N in atTop, n N * n N ≤ Nat.card (Γ (n N)) := by
    filter_upwards [long.eventually (large 1 one_pos)] with N le
    rw [show (3 - 1 : ℝ) = 2 by norm_num, Real.rpow_two, sq] at le
    exact_mod_cast le
  cases problem with
  | searchWithTarget length => exact called.of_searchWithTarget group size reads ratio
  | decisionWithTarget => exact called.of_decisionWithTarget group size reads ratio square noticeable
  | plantedDecision coprime =>
    exact called.of_plantedDecision group size reads ratio square noticeable (long.eventually coprime)
  | plantedRecovery => exact called.of_plantedRecovery group size reads ratio
  | search =>
    have slack := div_pos small pos
    have sparse := eventually_density_le (Γ := Γ) card_triple_le (by exact_mod_cast large) slack
    have planted := (solver (ι * ϑ + δ) (by linarith) (ι * x + δ) (by linarith)).recovery_of_search
      (y := ι * x + 3 * δ) size pos slack.le (long.eventually sparse) (by rw [mul_div_cancel₀ _ pos.ne']; linarith)
    exact planted.of_plantedRecovery group size reads ratio

end AverageThreeSum
