import AverageThreeSum.Statements
import Shared.Complexity.WordRAM.Random
import Shared.Cryptography.Monotonic
import Shared.LinearAlgebra.GrowthTactic

/-!
# First consequences of the definitions

A solver remains one if it is allowed more cost or less success. A reduction that works length by length carries over
both success at all large lengths and success at infinitely many.
-/

namespace AverageThreeSum
open Filter

variable {cost : Cost} {Q R : ℕ → Problem} {a b ι ϑ τ x : ℝ} {p p' : ℕ → ℝ}

theorem le_success_worstCase {X Y : Type} [Written X] [Written Y] [Nonempty X] {correct : X → Y → Prop} {A : X → Law Y}
    {p : ℝ} : p ≤ (worstCase correct).success A ↔ ∀ x, p ≤ (A x).pr (correct x) :=
  ⟨fun le x => le.trans (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => Law.pr_nonneg ..⟩ x), le_ciInf⟩

theorem Cost.AtMost.mono {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {A : ∀ n, X n → Law (Y n)}
    (h : cost.AtMost A a) (le : a ≤ b) : cost.AtMost A b := by
  have more : ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ a⌋₊ ≤ ⌊(n : ℝ) ^ b⌋₊ := (eventually_ge_atTop 1).mono fun n one =>
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 one) le)
  cases cost with
  | time =>
    obtain ⟨machine, runs⟩ := h
    exact ⟨machine, by filter_upwards [runs, more] with n runs more x using (runs x).mono more⟩
  | size =>
    exact (Eventually.and h more).mono fun n ⟨⟨wires, circuit, gates, same⟩, more⟩ =>
      ⟨wires.trans more, circuit, gates.mono more, same⟩

theorem HasSolver.mono (h : HasSolver cost R a p) (le : a ≤ b) : HasSolver cost R b p :=
  let ⟨A, cheap, solves⟩ := h
  ⟨A, cheap.mono le, solves⟩

theorem HasSolver.less (h : HasSolver cost R a p) (le : ∀ᶠ n in atTop, p' n ≤ p n) : HasSolver cost R a p' :=
  let ⟨A, cheap, solves⟩ := h
  ⟨A, cheap, by filter_upwards [le, solves] with n using le_trans⟩

/-- A constant probability is `n ^ (-o(1))`. -/
theorem HasSolver.weak {p : ℝ} (h : HasSolver cost R a fun _ => p) (pos : 0 < p) : HasWeakSolver cost R a :=
  fun δ (slack : 0 < δ) => (h.mono (le_add_of_nonneg_right slack.le)).less (by growth)

theorem tendsto_floor_rpow (pos : 0 < ι) : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ ι⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop)

/-- For `ι ≤ 1`, the numbers `⌊N ^ ι⌋` leave no gaps. -/
theorem exists_floor_rpow_eq (pos : 0 < ι) (le : ι ≤ 1) (n : ℕ) : ∃ N ≥ n, ⌊(N : ℝ) ^ ι⌋₊ = n := by
  have root : ((n : ℝ) ^ ι⁻¹) ^ ι = n := Real.rpow_inv_rpow n.cast_nonneg pos.ne'
  have nonneg : 0 ≤ (n : ℝ) ^ ι⁻¹ := by positivity
  refine ⟨⌈(n : ℝ) ^ ι⁻¹⌉₊, ?_, (Nat.floor_eq_iff (by positivity)).2 ⟨?_, ?_⟩⟩
  · rcases n.eq_zero_or_pos with rfl | one
    · exact Nat.zero_le _
    have := Real.self_le_rpow_of_one_le (Nat.one_le_cast.2 one) ((one_le_inv₀ pos).2 le)
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  · exact root.ge.trans (Real.rpow_le_rpow nonneg (Nat.le_ceil _) pos.le)
  · calc _ < ((n : ℝ) ^ ι⁻¹ + 1) ^ ι := Real.rpow_lt_rpow (Nat.cast_nonneg _) (Nat.ceil_lt_add_one nonneg) pos
      _ ≤ ((n : ℝ) ^ ι⁻¹) ^ ι + 1 ^ ι := Real.rpow_add_le_add_rpow nonneg zero_le_one pos.le le
      _ = n + 1 := by rw [root, Real.one_rpow]

/-- The best choice of `ι` is just below `1 / loss`. -/
theorem exists_ratio {loss gain bound : ℝ} (pos : 0 < loss) (lt : bound < gain / loss) :
    ∃ ι : ℚ, 0 < ι ∧ ι * loss < 1 ∧ bound < ι * gain := by
  have inverse : 0 < 1 / loss := one_div_pos.2 pos
  rcases le_or_gt gain 0 with loses | gains
  · obtain ⟨ι, above, below⟩ := exists_rat_btwn inverse
    refine ⟨ι, by exact_mod_cast above, (lt_div_iff₀ pos).1 below, lt.trans_le ?_⟩
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonpos_right below.le loses
  · have room : bound / gain < 1 / loss := by
      rw [div_lt_div_iff₀ gains pos, one_mul]
      exact (lt_div_iff₀ pos).1 lt
    obtain ⟨ι, above, below⟩ := exists_rat_btwn (max_lt inverse room)
    exact ⟨ι, by exact_mod_cast (le_max_left ..).trans_lt above, (lt_div_iff₀ pos).1 below,
      (div_lt_iff₀ gains).1 ((le_max_right ..).trans_lt above)⟩

/-- If the solver works at all large lengths, then so does the algorithm for the worst case. -/
theorem Reduces.solvable (h : Reduces cost Q τ R ϑ x ι) (pos : 0 < ι)
    (solver : HasSolver cost R ϑ fun n => (n : ℝ) ^ (-x)) : Solvable cost Q τ := by
  obtain ⟨A, cheap, solves⟩ := solver
  obtain ⟨B, fast, correct⟩ := h A cheap
  exact HasSolver.less ⟨B, fast, ((tendsto_floor_rpow pos).eventually solves).mp correct⟩ (by growth)

/-- If the solver works at infinitely many lengths, then so does the algorithm for the worst case. -/
theorem Reduces.infinitely_often (h : Reduces cost Q τ R ϑ x ι) (pos : 0 < ι) (le : ι ≤ 1) {A : Algorithm R}
    (cheap : cost.AtMost A ϑ) (solves : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (-x) ≤ (R n).success (A n)) :
    ∃ B : Algorithm Q, cost.AtMost B τ ∧ ∃ᶠ N : ℕ in atTop, 1 - 1 / (N : ℝ) ^ 5 ≤ (Q N).success (B N) := by
  obtain ⟨B, fast, correct⟩ := h A cheap
  refine ⟨B, fast, Frequently.mp (frequently_atTop.2 fun N₀ => ?_) correct⟩
  obtain ⟨n, large, works⟩ := frequently_atTop.1 solves N₀
  obtain ⟨N, larger, rfl⟩ := exists_floor_rpow_eq pos le n
  exact ⟨N, large.trans larger, works⟩

end AverageThreeSum
