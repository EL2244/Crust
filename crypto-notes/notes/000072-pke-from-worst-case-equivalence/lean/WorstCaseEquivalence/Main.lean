import WorstCaseEquivalence.Circuits.Counting
import WorstCaseEquivalence.Circuits.Regimes
import WorstCaseEquivalence.Scheme.QuantumAttackers
import WorstCaseEquivalence.Solver.Headline

/-!
# The theorems

The first five have the same two steps. An attacker gives a test that tells lossy keys from uniform ones (Lemma 6.3), and such a
test gives a solver for every instance (Theorem 5.1). The last three are corollaries.
`scheme_is_correct` and `scheme_is_efficient` are proved in `Scheme/`.
-/

namespace WorstCaseEquivalence
open Cryptography Filter

theorem main_theorem : MainTheorem := fun babai => by
  obtain ⟨extra, poly, test⟩ := Attacker.exists_test
  obtain ⟨c₀, c₁, pos, solver⟩ := exists_plain_solver babai poly
  refine ⟨c₀, c₁, pos, fun a => ?_⟩
  filter_upwards [test, solver a] with n test solver K s range hard A small
  obtain ⟨T, separates, circuit⟩ := test A _ small
  exact not_le.1 fun breaks => hard (solver K s range classicalCircuits T (separates.mono breaks) circuit)

theorem quantum_theorem : QuantumTheorem := fun babai => by
  obtain ⟨extra, poly, test⟩ := QuantumAttacker.exists_test
  obtain ⟨c₀, c₁, pos, solver⟩ := exists_plain_solver babai poly
  refine ⟨c₀, c₁, pos, fun a => ?_⟩
  filter_upwards [test, solver a] with n test solver K s range gates advice universal unitary hard A small allowed
  obtain ⟨T, separates, circuit⟩ := test gates advice universal unitary A _ (Nat.le_floor small) allowed
  exact not_le.1 fun breaks => hard (solver K s range (quantumCircuits universal advice) T (separates.mono breaks) circuit)

theorem solver_circuit : SolverCircuit := fun babai => by
  obtain ⟨extra, poly, test⟩ := Attacker.exists_test
  obtain ⟨c₀, c₁, pos, -, solver⟩ := exists_small_solver babai poly
  refine ⟨c₀, c₁, pos, fun a => ?_⟩
  filter_upwards [test, solver a] with n test solver K s range insecure
  simp only [Secure, not_forall, not_lt] at insecure
  obtain ⟨A, small, breaks⟩ := insecure
  obtain ⟨T, separates, circuit⟩ := test A _ small
  exact solver K s range classicalCircuits T (separates.mono breaks) circuit

theorem solver_size : SolverSize := fun babai => by
  obtain ⟨extra, ⟨d, poly⟩, test⟩ := Attacker.exists_test
  obtain ⟨c, n₀, reduction⟩ := exists_solver_circuit babai
  have overhead : ∀ᶠ n : ℕ in atTop, 3 + (n ^ d + d) ≤ 2 ^ Nat.log 2 n ^ 2 := by
    filter_upwards [eventually_ge_atTop (2 ^ (2 * d + 3))] with n large
    have log : 2 * d + 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two large
    have power : n ^ d ≤ 2 ^ ((Nat.log 2 n + 1) * d) :=
      pow_mul 2 _ d ▸ Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le d
    have small : d < 2 ^ ((Nat.log 2 n + 1) * d) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))
    calc _ ≤ 2 ^ ((Nat.log 2 n + 1) * d + 2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith)
  refine ⟨2 * c + 2, ?_⟩
  filter_upwards [test, overhead, eventually_ge_atTop n₀, eventually_ge_atTop 2] with n test overhead large two
    K A S u characteristic few small breaks
  have pos : 0 < u := Nat.pos_of_ne_zero fun zero => by norm_num [zero] at breaks
  obtain ⟨T, separates, circuit⟩ := test A S small
  obtain ⟨solver, size, correct⟩ := reduction classicalCircuits n K T _ u large characteristic pos few
    (separates.mono ((div_le_iff₀' (Nat.cast_pos.2 pos)).2 breaks)) circuit
  refine ⟨solver, HasRandomCirc.mono size ?_, correct⟩
  have log : 0 < Nat.log 2 n := Nat.log_pos one_lt_two two
  generalize Nat.log 2 (Nat.card K) = F, searchSize n K.q = B
  obtain ⟨M, hM, factor, one, more⟩ : ∃ M, 2 ^ Nat.log 2 n ^ (2 * c + 2) + F = M ∧ 2 ^ Nat.log 2 n ^ c + F ≤ M ∧ 1 ≤ M ∧
      3 + extra n ≤ M := by
    have up {k : ℕ} (le : k ≤ 2 * c + 2) : 2 ^ Nat.log 2 n ^ k ≤ 2 ^ Nat.log 2 n ^ (2 * c + 2) :=
      Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right log le)
    have := up (k := c) (by omega)
    have := up (k := 2) (by omega)
    have := poly n
    exact ⟨_, rfl, by omega, by omega, by omega⟩
  have attacker : 3 * S + extra n + 1 ≤ (S + 1) * M := by nlinarith
  have search : B ≤ B * M := Nat.le_mul_of_pos_right _ one
  rw [hM]
  calc _ ≤ ((S + 1) * M * u ^ c + B * M) * M ^ c := by gcongr
    _ = ((S + 1) * u ^ c + B) * M ^ (c + 1) := by ring
    _ ≤ _ := by gcongr <;> omega

theorem solver_machine : SolverMachine := fun babai => by
  obtain ⟨n₀, test⟩ := Attacker.exists_uniform_test
  obtain ⟨time, n₁, quasi, machine⟩ := exists_solver_machine babai
  refine ⟨time, max n₀ n₁, quasi, fun A choose guess => ?_⟩
  obtain ⟨T, fast, separates⟩ := test A choose guess
  obtain ⟨solver, runs, correct⟩ := machine T (ppt_iff.1 fast).approx
  refine ⟨solver, runs, fun n u K z large characteristic few breaks => ?_⟩
  have pos : 0 < u := Nat.pos_of_ne_zero fun zero => by norm_num [zero] at breaks
  exact correct n u K z ⟨by omega, characteristic, pos, few,
    (separates (n, z) (le_of_max_le_left large)).mono ((div_le_iff₀' (Nat.cast_pos.2 pos)).2 breaks)⟩

theorem headline : Headline := solver_machine.headline

theorem huge_characteristic : HugeCharacteristic := main_theorem.hugeCharacteristic

theorem polynomial_characteristic : PolynomialCharacteristic := main_theorem.polynomialCharacteristic

end WorstCaseEquivalence
