import MaxCutOneWay.CliquesFromCuts.Solvers
import MaxCutOneWay.Cuts.Finding
import MaxCutOneWay.Statements

/-!
# If cuts are hard, then so are cliques (Sections 1 and 10)

Lemma 9.3 turns an instance on `N` variables into graphs with `k` parts of `n ≈ 2 ^ (N / k)` vertices. So cliques are
hard at these lengths `n`, which are the powers of two. Theorem 10.1 needs hardness at all large lengths, so we also use
solvers that work somewhere between `n` and `2 n`. For a circuit this is free. For a program it costs a factor `n ^ 2`,
which hardly changes the exponent when `k` is large.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter Exponential

namespace CliquesFromCuts
variable {k : ℕ}

/-! ## The lengths of the two problems -/

scoped instance : Grows (fun N => cutVertices k N) (1 / k) := grows_cutVertices (fun _ => rfl) k
scoped instance [Model] : Param fun N => cutVertices k N := param_cutVertices (fun _ => rfl) k

/-- Every large power of two belongs to a large `N`. -/
theorem eventually_two_pow (pos : 0 < k) {Q : ℕ → Prop} (h : ∀ᶠ N in atTop, Q (cutVertices k N)) :
    ∀ᶠ ν in atTop, Q (2 ^ ν) := by
  obtain ⟨N₀, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop N₀] with ν large
  have holds := h (k * (ν - 1)) (le_trans (by omega) (Nat.le_mul_of_pos_left _ pos))
  rwa [cutVertices, Nat.mul_div_cancel_left _ pos, Nat.sub_add_cancel (by omega)] at holds

/-- The clique problem is solved at one of the lengths that belong to `N`. -/
abbrev SolvedNear (k : ℕ) (Solved : ℕ → Prop) (N : ℕ) : Prop :=
  ∃ m ∈ Set.Ico (cutVertices k N) (2 * cutVertices k N), Solved m

/-- Every large length belongs to a large `N`. -/
theorem eventually_not_solved (pos : 0 < k) {Solved : ℕ → Prop} (h : ∀ᶠ N in atTop, ¬ SolvedNear k Solved N) :
    ∀ᶠ m in atTop, ¬ Solved m := by
  obtain ⟨ν, h⟩ := eventually_atTop.1 (eventually_two_pow (Q := fun n => ¬ ∃ m ∈ Set.Ico n (2 * n), Solved m) pos h)
  filter_upwards [eventually_ge_atTop (2 ^ ν)] with m large solved
  have lower := Nat.pow_log_le_self 2 ((Nat.two_pow_pos _).trans_le large).ne'
  have upper := (Nat.lt_pow_succ_log_self one_lt_two m).trans_eq (pow_succ' ..)
  exact h _ (Nat.le_log_of_pow_le one_lt_two large) ⟨m, ⟨lower, upper⟩, solved⟩

theorem eventually_le_cutVertices (pos : 0 < k) (m : ℕ) : ∀ᶠ N in atTop, m ≤ cutVertices k N :=
  (eventually_ge_atTop (m * k)).mono fun _ le =>
    (Nat.le_succ_of_le ((Nat.le_div_iff_mul_le pos).2 le)).trans Nat.lt_two_pow_self.le

/-- Weights of `N + o(N)` bits are at most `n ^ (k + 1)`. -/
theorem weights_le (pos : 0 < k) {W : ℕ → ℕ} (grows : Grows W 1) : ∀ᶠ N in atTop, W N ≤ cutVertices k N ^ (k + 1) := by
  have parts : (0 : ℝ) < k := Nat.cast_pos.2 pos
  filter_upwards [grows.le ((k + 1) / k) ((one_lt_div parts).2 (lt_add_one _))] with N le
  have covers : (k + 1) * N ≤ (N / k + 1) * (k + 1) * k :=
    (Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ N pos).le).trans_eq (by ring)
  rw [← Nat.cast_le (α := ℝ), cutVertices, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine (le.trans_eq (scale_rpow ..)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ parts]
  exact_mod_cast covers

/-! ## The reduction -/

variable {P : ℕ → Problem} {γ' γ a : ℝ} (three : 3 ≤ k)
include three

/-- A solver of cost `n ^ (γ' k)` costs about `2 ^ (γ' N)`. -/
theorem covers (above : 2 / 3 < γ') (lt : γ' < a) : Covers a (1 / k) (γ' * k) :=
  have parts : (3 : ℝ) ≤ k := by exact_mod_cast three
  { pos := mul_pos (by linarith) (by linarith)
    time := by rwa [mul_assoc, mul_one_div_cancel (by linarith), mul_one]
    graphs := by linarith [one_div_le_one_div_of_le three_pos parts] }

variable (problem : ReducesToExactWeight P)
include problem

/-- By Lemma 9.3, an algorithm for cliques gives one for cuts, in either model and at the same `Good` lengths. -/
theorem exists_cut_solver [Model] {HasCost : NotionOfCost} (measures : Measures HasCost) (graphs : 2 * (1 / k) ≤ a)
    (faster : a < γ) (Good : ℕ → Prop)
    (solver : ∀ (W : ℕ → ℕ) (good : Filter ℕ),
      (∀ᶠ N in good, W N ≤ cutVertices k N ^ (k + 1)) → (∀ᶠ N in good, Good N) →
      Computes good a fun N (w : Weights k (cutVertices k N) (W N)) => hasZeroClique w) :
    ∃ A : ∀ N, (P N).Input → Law (P N).Output,
      HasCost A (exponential γ) ∧ ∀ᶠ N in atTop, Good N → (P N).SolvedBy (A N) := by
  have cliques : DecidesCliques (atTop ⊓ 𝓟 {N | Good N}) a (fun _ => k) fun N => N / k + 1 := fun W _ grows =>
    solver W _ ((weights_le (by omega) grows).filter_mono inf_le_left)
      (eventually_inf_principal.2 (.of_forall fun _ h => h))
  obtain ⟨input, output, A, realized, solves⟩ := cliques.solvable (ρ := 1 / k) (fun _ => by omega)
    (fun N => (Nat.lt_mul_div_succ N (by omega)).le) graphs inf_le_left problem
  exact ⟨A, funext (scale_rpow γ) ▸ measures.cost input output realized faster,
    eventually_inf_principal.1 (solves.filter_mono (le_inf le_rfl inf_le_left))⟩

variable (above : 2 / 3 < γ')
include above

/-- **For circuits,** cliques of every size are hard at all large lengths. -/
theorem hard_for_circuits (lt : γ' < γ) (hard : HardForCircuits P (exponential γ)) :
    HardForRandomCircuits (zeroWeightClique k (k + 1)) (power (γ' * k)) := by
  let _ := circuits
  obtain ⟨a, solver, lt⟩ := exists_between lt
  obtain ⟨t, reduction, faster⟩ := exists_between lt
  have covers := covers three above solver
  obtain ⟨A, small, solves⟩ := exists_cut_solver three problem circuits_measures covers.graphs reduction
    (SolvedNear k fun m => ∃ A, InSize A (power (γ' * k) m) ∧ (zeroWeightClique k (k + 1) m).SolvedBy A)
    fun _ _ => computes_of_circuits covers
  simp only [HardForRandomCircuits, ← not_and, ← not_exists]
  refine eventually_not_solved (k := k) (by omega) ?_
  filter_upwards [hard, small, solves, problem.without_coins (by linarith) faster]
    with N hard small solves deterministic near using hard (deterministic ⟨A N, small, solves near⟩)

/-- **For programs,** cliques of every size are hard at the large powers of two. -/
theorem hard_at_powers_of_two (lt : γ' < γ) (hard : HardForPrograms (2 ^ ·) P (exponential γ))
    {A : ∀ n, Weights k n (n ^ (k + 1)) → Law Bool} (program : InTime id A (power (γ' * k))) :
    ∀ᶠ ν in atTop, ¬ (zeroWeightClique k (k + 1) (2 ^ ν)).SolvedBy (A (2 ^ ν)) := by
  let _ := programs
  obtain ⟨a, solver, faster⟩ := exists_between lt
  have covers := covers three above solver
  obtain ⟨B, fast, solves⟩ := exists_cut_solver three problem programs_measures covers.graphs faster
    (fun N => (zeroWeightClique k (k + 1) (cutVertices k N)).SolvedBy (A (cutVertices k N)))
    fun _ _ => computes_of_program covers program (eventually_le_cutVertices (by omega))
  refine eventually_two_pow (k := k) (Q := fun n => ¬ (zeroWeightClique k (k + 1) n).SolvedBy (A n)) (by omega) ?_
  filter_upwards [hard B fast, solves] with N fails solves using mt solves fails

/-- **For programs,** large cliques are hard at all large lengths. -/
theorem hard_for_programs (lt : γ' < γ - 2 * (1 / k)) (hard : HardForPrograms (2 ^ ·) P (exponential γ)) :
    HardForPrograms id (zeroWeightClique k (k + 1)) (power (γ' * k)) := by
  intro A program
  let _ := programs
  obtain ⟨a, solver, faster⟩ := exists_between lt
  obtain ⟨B, fast, solves⟩ := exists_cut_solver three problem programs_measures (le_add_of_nonneg_right (by linarith))
    (lt_sub_iff_add_lt'.1 faster) (SolvedNear k fun m => (zeroWeightClique k (k + 1) m).SolvedBy (A m)) fun _ _ =>
      computes_of_program_near (A := A) (covers three above solver) program (eventually_le_cutVertices (by omega))
  refine eventually_not_solved (k := k) (by omega) ?_
  filter_upwards [hard B fast, solves] with N fails solves using mt solves fails

end CliquesFromCuts

open CliquesFromCuts in
theorem cliques_are_as_hard_as_cuts : CliquesAreAsHardAsCuts := by
  intro γ' γ above lt P mem
  obtain ⟨P', problem, forCircuits, forPrograms⟩ := exists_as_hard mem (2 ^ ·) (exponential γ)
  refine ⟨fun hard k three => hard_for_circuits three problem above lt (forCircuits hard),
    fun hard => ⟨?_, fun k three _ => hard_at_powers_of_two three problem above lt (forPrograms hard)⟩⟩
  -- For large `k`, the loss `2 / k` fits between the two exponents.
  have loss : ∀ᶠ k : ℕ in atTop, 1 / k < (γ - γ') / 2 :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (by linarith)
  filter_upwards [loss, eventually_ge_atTop 3] with k loss three
  exact hard_for_programs three problem above (by linarith) (forPrograms hard)

end MaxCutOneWay
