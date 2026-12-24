import EquivalenceEncryption.Rigidity
import EquivalenceEncryption.Security.FindingTheCells

/-! # Whoever can decrypt can find the permutation (Sections 9.2 and 9.3)

If the code is rigid, a noisy table is uniform in every respect but its secret sum (`Security/Overwriting`). So overwriting a cell
either changes nothing or erases the message, and an attacker's rate of success shows which (`Security/FindingTheCells`). Once the
secret cells are known, a linear system gives their entries (`Security/FindingTheEntries`). -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Real

theorem small_relations_are_multiples : SmallRelationsAreMultiples := fun _ _ _ _ _ _ hG rigid secret X small =>
  rigid.eq_smul_of_small hG secret fun i j => ⟨X i j, small i j, rfl⟩

theorem only_the_secret_sum_survives : OnlyTheSecretSumSurvives := fun _ _ _ _ _ _ hG _ small selfDual rigid secret =>
  RigidKey.noisyTable_eq ⟨hG, by omega, small, selfDual, rigid, secret⟩

theorem overwriting_cells : OverwritingCells := fun _ _ _ _ _ _ hG _ small selfDual rigid secret =>
  RigidKey.overwrite_noisyTable ⟨hG, by omega, small, selfDual, rigid, secret⟩

theorem diagonal_symmetries_are_scalar : DiagonalSymmetriesAreScalar := fun _ _ _ _ pos rigid _ => (rigid.mono pos).diagonal_const

/-- **Theorem 9.5.** The solver succeeds half of the time on every key that is rigid and on which the attacker keeps half of its
advantage, and there are many such keys. -/
theorem le_success_solveFromTests {G : Symmetry} {p : OddPrime} {n B t : ℕ} (hG : G ≠ .monomial) (four : 4 ∣ n) (long : 2 ^ 11 ≤ n)
    (wide : 4 ≤ B) (narrow : B ≤ n) (large : (16 * B + 4) ^ 4 ≤ p.val) (A : Instance p n → Strategy (Ciphertext p n t)) (ε : ℚ)
    (q : ℕ) (pos : 0 < ε) (advantage : ε ≤ cpaAdvantage (randomInstance G p n) (encrypt B t) A)
    (many : 32 * log (4 * n ^ 2) / ε ^ 2 ≤ q) :
    ε / 4 - 1 / 2 ^ n ≤ success G fun I => (testResults B q I (A I)).map (solveFromTests ε I) := by
  classical
  let g (I : Instance p n) : ℝ := |edge (wins (A I) (encrypt B t I))|
  have mean_g : ε ≤ (randomInstance G p n).ex fun key => g key.1 :=
    (advantage.trans_eq (cpaAdvantage_eq ..)).trans (Law.abs_ex_le ..)
  have mostly_rigid : ((randomInstance G p n).pr fun key => ¬Rigid B key.1.1) ≤ 1 / 2 ^ n :=
    (pr_randomInstance_code G (¬Rigid B ·)).trans_le ((most_codes_are_rigid p n B four (by omega) (by omega) large).2 long narrow)
  have each_key (key) (drawn : key ∈ (randomInstance G p n).support) : g key.1 / 2 - ε / 4 - (if ¬Rigid B key.1.1 then 1 else 0) ≤
      ((testResults B q key.1 (A key.1)).map (solveFromTests ε key.1)).pr (Solves G key.1) := by
    have g_le : g key.1 ≤ 1 := Law.abs_ex_le_const _ abs_score
    have ε_pos : (0 : ℝ) < ε := by exact_mod_cast pos
    by_cases good : Rigid B key.1.1 ∧ ε / 2 ≤ g key.1
    · obtain ⟨selfDual, secret⟩ := of_mem_randomInstance four drawn
      have small : 2 * B < p.val := lt_of_lt_of_le (by omega) ((Nat.le_self_pow (by omega) _).trans large)
      refine le_trans ?_ (RigidKey.half_le_pr_solves ⟨hG, by omega, small, selfDual, good.1, secret⟩ (by omega) pos many good.2)
      split_ifs <;> linarith
    · refine le_trans ?_ (Law.pr_nonneg ..)
      split_ifs with rigid
      · linarith [not_le.1 (not_and.1 good rigid)]
      · linarith
  refine le_trans ?_ (Law.ex_mono_support _ each_key)
  rw [Law.ex_sub, Law.ex_sub, Law.ex_div_const, Law.ex_const, ← Law.pr_eq]
  linarith

theorem attacker_gives_solver : AttackerGivesSolver :=
  ⟨fun _ _ x => solveFromTests x.1.val x.2.1 x.2.2, by unfold Efficient; polytime, fun _ _ _ _ _ => le_success_solveFromTests⟩

end EquivalenceEncryption
