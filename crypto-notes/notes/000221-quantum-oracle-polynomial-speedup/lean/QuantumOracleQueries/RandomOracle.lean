import QuantumOracleQueries.Background.ClassicalInQuantum
import QuantumOracleQueries.Fakes.Machines
import QuantumOracleQueries.RandomOracle.Replay
import QuantumOracleQueries.RandomOracle.SampledOracle
import QuantumOracleQueries.Rare
import QuantumOracleQueries.Simulation.ClassicalEve
import QuantumOracleQueries.Statements.PartII

/-!
# Section 8: BQP versus BPP relative to a random oracle

If `PromiseBQP ⊆ PromiseBPP`, then Eve runs on a classical computer. She fails on so few oracles that, by the Borel–Cantelli
lemma, she simulates a given quantum machine on all long inputs for almost every oracle. Conversely, a problem that is hard for
probabilistic machines stays hard for almost every oracle. The steps are in the folder `RandomOracle`:

* `BoundedError`: repetition, and hardwiring the short inputs;
* `Machines`: there are only countably many machines;
* `Replay`: Eve is an ordinary probabilistic oracle machine;
* `SampledOracle`: the argument of Bennett and Gill for the converse.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Shared.Quantum
open MeasureTheory (ae_all_iff)

/-! ## If the classes collapse -/

/-- For almost every oracle, a probabilistic machine matches the acceptance probability of a given quantum machine to within
1/10 on all long inputs. -/
theorem almostSurely_simulated (collapse : PromiseBQP ⊆ PromiseBPP) {Q : QProgram ℕ (List Bool) fun _ => Bool}
    (hQ : Q.IsPolyTime) : ∀ᵐ O ∂randomLanguage, ∃ p, AcceptsWithCoins (PWith {O}) p ∧
      ∃ N, ∀ x, N ≤ x.length → |Q.prob (languageGate O) x (· = true) - p x| ≤ 1 / 10 := by
  -- On the input `x`, the machine is an attack `A x` on a finite table. Eve simulates it with `ε = 1/10`.
  obtain ⟨n, name, A, fakeable, hname, distinct, same⟩ := exists_attack_of_machine hQ
  obtain ⟨B, efficient, eve⟩ :=
    fakeable.exists_classical_eve collapse (E := fun _ => 10) (k := fun x => 2 * x.length + 8) (by ptime) (by ptime)
  let table (O : Lang) (x : List Bool) : Oracle (n x) 1 := fun i _ => O.boolIndicator (name x i)
  let Fails (x : List Bool) (H : Oracle (n x) 1) := 1 / 10 < |((A x).run H).pr (· = true) - ((B x).run H).pr (· = true)|
  -- Her parameter `k` is so large that the chances of failure have a finite sum over all inputs.
  have rare (x : List Bool) : randomLanguage.real {O | Fails x (table O x)} ≤ 1 / 4 ^ x.length := by
    refine (randomLanguage_table (distinct x) fun t => Fails x fun i _ => t i).trans_le ?_
    calc _ = (unif (Oracle (n x) 1)).pr (Fails x) :=
          pr_unif_equiv (Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) Bool).symm) (Fails x)
      _ ≤ 16 * 10 / 2 ^ (2 * x.length + 8) := by
          simpa [Fails] using (eve x (by norm_num) (by omega)).rarely_fails (by norm_num) (by omega) (· = true)
      _ = 160 / 256 / 4 ^ x.length := by rw [pow_add, pow_mul]; norm_num; ring
      _ ≤ 1 / 4 ^ x.length := by gcongr; norm_num
  refine (almostSurely_long_inputs rare).mono fun O ⟨N, matches_long⟩ => ?_
  refine ⟨_, efficient.acceptsWithCoins (H := table O) ((OTime.ask hname).apply fun _ b (_ : Fin 1) => b), N, fun x long => ?_⟩
  rw [← same]
  exact not_lt.1 (matches_long x long)

/-- **Corollary 8.1,** first claim. -/
theorem random_oracle_collapse : RandomOracleCollapse := by
  intro collapse
  refine (ae_all_iff.2 fun Q : {Q : QProgram ℕ (List Bool) fun _ => Bool // Q.IsPolyTime} =>
    almostSurely_simulated collapse Q.2).mono ?_
  rintro O simulated A ⟨Q, hQ, yes, no⟩
  obtain ⟨p, machine, N, close⟩ := simulated ⟨Q, hQ⟩
  refine mem_promiseBPPWith.2 (machine.inBP N fun x long => ?_)
  obtain ⟨above, below⟩ := abs_le.1 (close x long)
  exact ⟨fun h => by linarith [yes x h], fun h => by linarith [no x h]⟩

/-! ## If they do not -/

/-- **Corollary 8.1,** second claim. -/
theorem random_oracle_separation : RandomOracleSeparation := by
  intro separation
  obtain ⟨A, easy, hard⟩ := Set.not_subset.1 separation
  refine (ae_all_iff.2 fun M : RandomizedMachine => M.almostSurely_fails hard).mono fun O all_fail collapse => ?_
  obtain ⟨M, solves⟩ := exists_randomizedMachine (collapse (promiseBQP_subset_promiseBQPWith O easy)) (.const 2)
  exact all_fail M fun x => ⟨fun h => le_trans (by norm_num) ((solves x).1 h), fun h => ((solves x).2 h).trans (by norm_num)⟩

/-- **A random oracle separates the two classes only if they differ without it.** -/
theorem random_oracle_equality : RandomOracleEquality := fun equal =>
  (random_oracle_collapse equal.subset).mono fun O collapse => collapse.antisymm (promiseBPPWith_subset_promiseBQPWith O)

end QuantumOracleQueries
