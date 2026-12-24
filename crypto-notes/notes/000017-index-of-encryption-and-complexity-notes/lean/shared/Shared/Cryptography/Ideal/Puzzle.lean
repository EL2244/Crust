import Shared.Cryptography.Ideal.Protocols
import Shared.Cryptography.Ideal.RandomOracle
import Shared.Cryptography.Ideal.Simulation

/-!
# One of Merkle's puzzles

A check on the definition of `OracleProtocol`. Alice sends the hash of a random point, and Bob finds the point by trying all of
them. They agree, and an eavesdropper has to ask about as many queries as Bob.
-/

noncomputable section
namespace Cryptography

theorem exists_puzzle (Q R : Type) [Fintype Q] [Nonempty Q] [Fintype R] [Nonempty R] :
    ∃ P : OracleProtocol Q R Q Unit R Q, P.Budget (randomOracle Q R) 1 (Fintype.card Q) ∧
      P.error (randomOracle Q R) ≤ (Fintype.card Q).choose 2 / Fintype.card R ∧
      ∀ (n : ℕ) E, (∀ t, (E t).AtMost n) →
        P.success (randomOracle Q R) E ≤ (n + 1) / Nat.card Q + (n + 1) / Nat.card R := by
  classical
  obtain ⟨table, few, reads⟩ := HasQueries.pi fun x : Q => HasQueries.query (R := R) x
  let search (t : List R) : QueryAlg Q R Q := table.map fun O => Classical.epsilon fun x => [O x] = t
  refine ⟨⟨unif Q, Law.pure (), 1, fun x _ => .query x, fun _ _ => .ret (Classical.arbitrary R), fun x _ => .ret x,
    fun _ => search⟩, fun O _ x _ _ _ => ⟨?_, ?_⟩, ?_, fun n E hE => ?_⟩
  · exact List.toFinset_card_le _
  · exact ((few.map _).card_le O).trans_eq (mul_one _)
  · refine le_trans ?_ (pr_not_injective_le_choose (ι := Q) (α := R))
    rw [Law.pr_eq]
    refine Law.ex_mono _ fun O => Law.ex_le_const _ fun x => ?_
    split_ifs with inj
    · refine (Law.pr_eq_zero _ fun _ => not_not.2 (show x = (search [O x]).run O from ?_)).le
      rw [QueryAlg.run_map, reads]
      exact inj (List.head_eq_of_cons_eq (Classical.epsilon_spec (p := fun y => [O y] = [O x]) ⟨x, rfl⟩)).symm
    · exact Law.pr_le_one _ _
  · refine le_trans ?_ (randomOracle_oneWay (A := fun y => E [y]) fun _ => hE _)
    refine (Law.ex_comm (randomOracle Q R) (unif Q) _).trans_le (Law.ex_mono _ fun x => ?_)
    exact (randomOracle Q R).pr_mono (E := fun O => (E [O x]).run O = x) fun O => congrArg O

end Cryptography
