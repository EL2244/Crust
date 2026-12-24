import OneInstance.Solver.Constants
import OneInstance.Gates.Solver
import OneInstance.Scheme.Message
import OneInstance.Scheme.Decryption
import OneInstance.Cost.Programs
import OneInstance.Cost.Quantum

/-!
# Making one LWE instance look like many

The argument has four parts, each in its own folder.

* `Solver`: by shuffling, padding and mixing, one LWE instance supplies any number of trials of a test, and votes over these
  trials find the secret.
* `Gates`: apart from its runs of the test, this solver is a small Boolean circuit.
* `Scheme`: an eavesdropper who finds the message gives such a test.
* `Cost`: programs, with or without qubits, can be run inside a circuit with costs that add.

This file puts them together. The statements `SpareRows`, `ComparingCounts`, `Sampler`, `Loss` and `DecryptionSucceeds` are
proved along the way.
-/

namespace OneInstance
open Parameters

set_option exponentiation.threshold 600

private theorem Λ_pos {P : Parameters} : P ∈ sets → 0 < P.Λ := by
  revert P
  simp [sets, set₁, set₂, set₃, Real.rpow_pos_of_pos]

private theorem le_G {P : Parameters} : P ∈ sets → 2 ^ 42 ≤ P.G := by
  revert P
  simp [sets, set₁, set₂, set₃]

private theorem G_pos {P : Parameters} (listed : P ∈ sets) : 0 < P.G := lt_of_lt_of_le (by decide) (le_G listed)

/-! ## The reductions -/

/-- **Remark 6.3.** The solver succeeds, and it is cheap. -/
theorem test_solves_lwe : TestSolvesLWE := by
  intro P listed δ positive le_one limit
  obtain ⟨K, succeeds, cheap⟩ : ∃ K : Layout P, K.Succeeds ∧ K.Cheap := by
    simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    exacts [⟨layout₁, succeeds₁, cheap₁⟩, ⟨layout₂, succeeds₂, cheap₂⟩, ⟨layout₃, succeeds₃, cheap₃⟩]
  obtain ⟨R₁, R₂, R₁_pos, R₂_pos, few, solves⟩ := succeeds δ positive le_one limit
  have countable : (K.trials R₁ R₂ : ℝ) ≤ P.Wmax := by
    linarith [div_le_self (Nat.cast_nonneg (α := ℝ) P.Wmax) (Nat.one_le_cast.2 (G_pos listed))]
  exact ⟨K.solver R₁ R₂, K.trials R₁ R₂, few, cheap R₁ R₂ R₁_pos R₂_pos (Nat.cast_le.1 countable), solves⟩

/-- The same, starting from a bound `R` on the number of runs. -/
theorem exists_solver {P : Parameters} (listed : P ∈ sets) {R : ℝ} (enough : P.Λ ≤ R) (limit : R ≤ P.Wmax / P.G) :
    ∃ (solver : P.Test → P.Solver) (runs : ℕ), runs ≤ R ∧ BlackBox solver runs (runs * P.G) ∧
      ∀ D, ¬P.GapAtMost D √(P.Λ / R) → 1 / 2 ≤ P.solves (solver D) := by
  have Λ_pos := Λ_pos listed
  have R_pos := Λ_pos.trans_le enough
  have trials : P.Λ / √(P.Λ / R) ^ 2 = R := by rw [Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨solver, runs, few, circuit, solves⟩ := test_solves_lwe P listed √(P.Λ / R) (by positivity)
    (Real.sqrt_le_one.2 ((div_le_one R_pos).2 enough)) (trials.trans_le limit)
  exact ⟨solver, runs + 2, by push_cast; linarith, circuit.mono (by omega) le_rfl, fun D gap => solves D (not_le.1 gap).le⟩

/-- **The headline.** An eavesdropper gives a test, and a test gives a solver. -/
theorem eavesdropper_solves_lwe : EavesdropperSolvesLWE := by
  intro p likely le_one
  have p_pos : 0 < p := lt_of_lt_of_le (by positivity) likely
  have enough : set₁.Λ ≤ 2 ^ 35 / p := le_trans (by numerical) (le_div_self (by positivity) p_pos le_one)
  have limit : 2 ^ 35 / p ≤ set₁.Wmax / set₁.G := by
    rw [show set₁.Wmax = 2 ^ 240 * 2 ^ 86 from pow_add 2 240 86, show set₁.G = 2 ^ 47 from rfl, div_le_iff₀ p_pos]
    push_cast
    linarith
  obtain ⟨solver, runs, few, circuit, solves⟩ := exists_solver (by simp [sets]) enough limit
  let position : Fin 32 ≃ set₁.Position := (finSumFinEquiv (m := 16) (n := 16)).symm
  refine ⟨fun i E => solver (set₁.messageTest (position i) E), runs, few, fun i => ?_, fun E finds => ?_⟩
  · exact (circuit.nest (blackBox_messageTest (by simp [sets]) _)).mono le_rfl
      (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by decide))
  · obtain ⟨i, gap⟩ := exists_position likely finds
    exact ⟨position.symm i, solves _ (by rwa [position.apply_symm_apply, div_div_eq_mul_div])⟩

/-! ## What follows from the assumption -/

/-- The assumption excludes every cheap circuit that solves LWE by running a cheap algorithm. -/
theorem Parameters.Hard.cost_gt {P : Parameters} {𝒜 : Algorithms} {W T runs gates : ℕ}
    {Q R : Type} [Complexity.Bits Q] [Complexity.Bits R] {solver : (Q → Law R) → P.Solver} {A : Q → Law R}
    (hard : P.Hard 𝒜 W) (adds : 𝒜.CostsAdd) (circuit : BlackBox solver runs gates) (cost : 𝒜.Computes A T)
    (solves : 1 / 2 ≤ P.solves (solver A)) : W < runs * T + gates := by
  by_contra! within
  have total := adds (circuit.mono le_rfl (s' := W - runs * T) (by omega)) cost
  rw [Nat.add_sub_cancel' (by omega)] at total
  exact absurd (hard _ total) (not_lt.2 solves)

/-- An eavesdropper who outperformed key search would give a solver of cost at most `2¹⁷⁸`. -/
theorem no_better_than_key_search : NoBetterThanKeySearch := by
  intro hard E T cost
  by_contra! better
  have T_nonneg := Nat.cast_nonneg (α := ℝ) T
  obtain ⟨solver, runs, few, circuit, solves⟩ :=
    eavesdropper_solves_lwe (set₁.finds E) (by linarith) (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
  obtain ⟨i, solves⟩ := solves E le_rfl
  have costly : (2 : ℝ) ^ 178 < runs * T + runs * 2 ^ 48 := by
    exact_mod_cast hard.cost_gt programs_costsAdd (circuit i) cost solves
  rw [le_div_iff₀ (by linarith)] at few
  linarith [mul_le_mul_of_nonneg_left better.le (Nat.cast_nonneg (α := ℝ) runs)]

/-- **The theorem, the corollary and the hybrid argument,** with the limit in the form that the proof uses. -/
theorem larger_costs : LargerCosts := by
  intro 𝒜 adds P listed W W_pos hard
  have G_pos := G_pos listed
  -- A test with a larger gap would give a solver with at most `W / (T + G)` runs.
  have gap (D : P.Test) (T : ℕ) (cost : 𝒜.Computes D T) (limit : W * P.G ≤ P.Wmax * (T + P.G)) :
      P.GapAtMost D √(P.Λ * (T + P.G) / W) := by
    rw [← div_div_eq_mul_div]
    by_contra gap
    have enough : P.Λ ≤ W / (T + P.G) := le_of_not_ge fun few =>
      gap (P.gapAtMost_of_one_le D (Real.one_le_sqrt.2 ((one_le_div (by positivity)).2 few)))
    obtain ⟨solver, runs, few, circuit, solves⟩ := exists_solver listed enough
      (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast limit)
    have costly : (W : ℝ) < runs * T + runs * P.G := by exact_mod_cast hard.cost_gt adds circuit cost (solves D gap)
    rw [le_div_iff₀ (by positivity)] at few
    linarith
  refine ⟨gap, fun N E T cost limit => ?_, fun J O X F p T rare keyTests challengeTests limit => ?_⟩
  · -- The tests that are made from the eavesdropper cost at most `T + 2mN + G`.
    refine finds_le_of_gaps listed E (Real.sqrt_nonneg _) fun i => ?_
    have gap := gap (P.messageTest i E) _
      (adds ((blackBox_messageTest listed i).mono le_rfl (Nat.add_le_add_left (le_G listed) _)) cost)
      (limit.trans_eq (by ring))
    rwa [show ((1 * T + (2 * P.m * N + P.G) : ℕ) + P.G : ℝ) = T + 2 * P.m * N + 2 * P.G by push_cast; ring] at gap
  · -- This bounds the gap at every position.
    exact hybrid_of_gaps listed (Real.sqrt_nonneg _) rare (fun i => gap _ T (keyTests i) limit)
      fun c j => gap _ T (challengeTests c j) limit

section
variable {𝒜 : Algorithms} (adds : 𝒜.CostsAdd)
include adds

/-- **Theorem 3.3.** -/
theorem search_to_decision_for : SearchToDecisionFor 𝒜 := fun P listed W W_pos limit hard D T cost =>
  (larger_costs 𝒜 adds P listed W W_pos hard).1 D T cost (Nat.mul_le_mul limit (by omega))

/-- **Corollary 4.2.** -/
theorem finding_the_message_for : FindingTheMessageFor 𝒜 := fun P listed W W_pos limit hard N E T cost =>
  (larger_costs 𝒜 adds P listed W W_pos hard).2.1 N E T cost (Nat.mul_le_mul limit (by omega))

/-- **Lemma 7.2.** -/
theorem hybrid_argument_for : HybridArgumentFor 𝒜 := fun P listed W W_pos limit hard J O X F p T rare keys challenges =>
  (larger_costs 𝒜 adds P listed W W_pos hard).2.2 J O X F p T rare keys challenges (Nat.mul_le_mul limit (by omega))

end

theorem any_algorithms : AnyAlgorithms := fun _ adds =>
  ⟨search_to_decision_for adds, finding_the_message_for adds, hybrid_argument_for adds⟩

theorem search_to_decision : SearchToDecision := search_to_decision_for programs_costsAdd

theorem finding_the_message : FindingTheMessage := finding_the_message_for programs_costsAdd

theorem hybrid_argument : HybridArgument := hybrid_argument_for programs_costsAdd

theorem quantum_attackers : QuantumAttackers := fun gates price => any_algorithms _ (quantumPrograms_costsAdd gates price)

end OneInstance
