import QuantumOracleQueries.Sanity.ClassicalQueries
import QuantumOracleQueries.Statements.Remarks
import Shared.Cryptography.Ideal.RandomOracle
import Shared.Quantum.Algorithms.Classical
import Shared.Quantum.Algorithms.Grover

/-!
# Some loss is unavoidable

Grover's search finds the seed of a generator with the square root of the classical number of queries. The generator's game is
classical and makes one query, so the `T²` in the bound for classical games cannot be improved.
-/

noncomputable section
namespace QuantumOracleQueries
open Function Shared.Quantum
open Cryptography (QueryAlg)

variable {n m : ℕ}

/-! ## The game -/

theorem generatorGame_isClassical : (generatorGame n m).IsClassical 1 := by
  refine ⟨(unif Bool).bind fun c => if c then (unif (BitString n)).map fun s => .ask s fun a => .ret (a, c)
    else (unif (BitString m)).map fun a => .ret (a, c), fun P possible => ?_, fun H => ?_⟩
  · obtain ⟨_ | _, -, possible⟩ := Law.mem_support_bind.1 possible <;>
      obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 possible <;> simp [QueryAlg.AtMost]
  · rw [Law.bind_map]
    exact Law.bind_congr (unif Bool) fun c => by cases c <;> rfl

/-- Success is one half plus half the advantage in telling an output of the generator from a random string. -/
theorem success_generatorGame (A : Eavesdropper n m m) : (generatorGame n m).success A = 1 / 2 +
    (((unif (Oracle n m)).ex fun H => (unif (BitString n)).ex fun s => (A (H s) H).mass true) -
      (unif (Oracle n m)).ex fun H => (unif (BitString m)).ex fun a => (A a H).mass true) / 2 := by
  have complement (μ : Law Bool) : μ.mass false = 1 - μ.mass true := by
    rw [← μ.sum_mass, Fintype.sum_bool, add_sub_cancel_left]
  simp [Game.success, generatorGame, ex_unif_bool, complement, Law.ex_div_const, Law.ex_add, Law.ex_sub]
  ring

/-! ## Classical queries -/

/-- **Classical queries notice the generator only by asking for its seed.** -/
theorem classical_advantage_le {Q : ℕ} (B : BitString m → ClassicalQueryAlgorithm (BitString n) (BitString m) Bool)
    (few : ∀ a, (B a).queries ≤ Q) : |((generatorGame n m).success fun a => (B a).run) - 1 / 2| ≤ Q / 2 ^ n := by
  -- Draw the input first, and plant it in the oracle at the seed.
  have planted : ((unif (Oracle n m)).ex fun H => (unif (BitString n)).ex fun s => ((B (H s)).run H).mass true) =
      (unif (Oracle n m)).ex fun H => (unif (BitString m)).ex fun a =>
        (unif (BitString n)).ex fun s => ((B a).run (update H s a)).mass true := by
    simp only [Law.ex_comm (unif (BitString m)) (unif (BitString n)), Law.ex_comm (unif (Oracle n m)) (unif (BitString n))]
    refine Law.ex_congr _ fun s => ?_
    rw [unif_fun (BitString n), Law.ex_pi_update _ s]
    simp only [update_self]
  have unnoticed (H : Oracle n m) (a : BitString m) :
      Close (Q / 2 ^ n) ((unif (BitString n)).bind fun s => (B a).run (update H s a)) ((B a).run H) := by
    obtain ⟨trees, depth, run⟩ := (B a).exists_trees
    simp only [run, Law.map]
    rw [Law.bind_comm]
    refine .bind_support _ fun g hg => ?_
    rw [← Law.bind_const (unif (BitString n)) (.pure (g.run H))]
    refine (Close.of_bad _ (bad := fun s => ∃ i ∈ g.asked H, s = i) fun s missed =>
      congrArg _ (QueryAlg.run_congr fun i hi => update_of_ne (fun e => missed ⟨i, hi, e.symm⟩) _ _)).mono ?_
    rw [div_eq_mul_one_div]
    exact ((depth g hg).mono (few a)).pr_guess_le H (by positivity) fun i => by simp [pr_unif_eq]
  rw [success_generatorGame, planted, add_sub_cancel_left, abs_div, abs_two]
  exact (half_le_self (abs_nonneg _)).trans
    (Law.abs_ex_sub_le_const _ fun H => Law.abs_ex_sub_le_const _ fun a => unnoticed H a (· = true))

/-! ## Quantum queries -/

/-- **Grover's search** looks for a seed of `a` with `T` queries, and one more query checks it. -/
theorem exists_seed_search {T : ℕ} (enough : 2 ^ n ≤ T ^ 2) (a : BitString m) :
    ∃ A : QuantumQueryAlgorithm (BitString n) (BitString m) Bool, A.queries ≤ T + 1 ∧
      (∀ H s, H s = a → 1 / 4 ≤ (A.run H).mass true) ∧ ∀ H, (∀ s, H s ≠ a) → (A.run H).mass true = 0 := by
  have positive : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at enough)
  obtain ⟨search, cost, finds⟩ := grover_search_unknown (BitString n) positive
  obtain ⟨test, cost', outputs⟩ := (search.hasQueryAlgorithm isUnitary_phaseOracle).bind isUnitary_phaseOracle
    (HasQueryAlgorithm.read_bit fun x : BitString n → Bool => x)
  -- A query flips the sign of the positions that hold `a`.
  let A : QuantumQueryAlgorithm (BitString n) (BitString m) Bool :=
    ⟨Bool, fun _ y => Matrix.diagonal fun b => if b && decide (y = a) then -1 else 1,
      fun _ _ => isUnitary_diagonal fun _ => by split_ifs <;> simp, test⟩
  have accepts (H : Oracle n m) :
      (A.run H).mass true = search.prob (phaseOracle fun s => decide (H s = a)) fun s => decide (H s = a) = true := by
    have oracle : A.oracle H = phaseOracle fun s => decide (H s = a) := by
      ext ⟨i, b⟩ ⟨j, c⟩
      by_cases h : i = j <;> simp [A, QuantumQueryAlgorithm.oracle, controlled_apply, phaseOracle, Matrix.diagonal_apply, h]
    exact (test.pr_law (isIsometry_controlled fun i => A.gate_isUnitary i (H i)) _).trans
      ((congrArg (test.prob · _) oracle).trans ((outputs _ _).trans (search.pr_law (isUnitary_phaseOracle _) _)))
  refine ⟨A, cost'.trans (Nat.succ_le_succ cost), fun H s seed => (finds _ ?_).trans (accepts H).ge, fun H none => ?_⟩
  · calc (1 : ℝ) = 2 ^ n * (unif (BitString n)).mass s := by simp [mass_unif]
      _ ≤ _ := mul_le_mul (by exact_mod_cast enough) (Law.mass_le_pr _ (decide_eq_true seed))
          (Law.mass_nonneg _ _) (by positivity)
  · simp [accepts, QueryAlgorithm.prob, none]

/-- The search finds a seed with probability `1/4` if there is one, and at most `1/16` of the random strings have one. -/
theorem loss_is_unavoidable : LossIsUnavoidable := by
  classical
  refine ⟨3, fun n => ⟨?_, fun Q B few => by linarith [(abs_le.1 (classical_advantage_le B few)).2]⟩⟩
  have enough : 2 ^ n ≤ ⌈√(2 ^ n)⌉₊ ^ 2 := by exact_mod_cast (Real.sqrt_le_iff.1 (Nat.le_ceil √(2 ^ n))).2
  choose A cost finds rejects using exists_seed_search (m := n + 4) enough
  refine ⟨A, fun a => (Nat.cast_le.2 (cost a)).trans ?_, ?_⟩
  · push_cast
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 ^ n)), Real.one_le_sqrt.2 (one_le_pow₀ (M₀ := ℝ) (n := n) one_le_two)]
  have real := Law.const_le_ex (unif (Oracle n (n + 4))) fun H => Law.const_le_ex (unif (BitString n)) fun s => finds _ H s rfl
  have random (H : Oracle n (n + 4)) : ((unif (BitString (n + 4))).ex fun a => ((A a).run H).mass true) ≤ 1 / 16 :=
    calc _ ≤ 0 + (unif (BitString (n + 4))).pr fun a => ∃ s, a = H s :=
          Law.ex_le_add_pr _ le_rfl (fun _ => Law.mass_le_one _ _) fun a none => (rejects a H fun s e => none ⟨s, e.symm⟩).le
      _ ≤ 0 + _ := add_le_add le_rfl (Law.pr_exists_le_card_mul_const _ fun s => (pr_unif_eq (H s)).le)
      _ = 1 / 16 := by simp [pow_add]; field_simp
  rw [success_generatorGame]
  linarith [Law.ex_le_const (unif (Oracle n (n + 4))) random]

end QuantumOracleQueries
