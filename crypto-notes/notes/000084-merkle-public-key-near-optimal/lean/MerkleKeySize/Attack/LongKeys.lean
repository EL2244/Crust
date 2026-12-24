import MerkleKeySize.Attack.Attacker

/-!
# However long the public key, `O(W²)` queries are enough

The paper quotes this from Barak and Mahmoody, to simplify its bound when `b > W`. For two messages it follows from the same
attacker, if we count Alice's queries in place of information. A rehearsal can notice the public key, and Bob can meet a
lie, only at a query of key generation that Eve has not recorded. Each such query is recorded the first time that a
rehearsal finds it, and there are at most `W` of them.
-/

noncomputable section
namespace MerkleKeySize.KEM
open Cryptography Record Finset
open scoped Classical

variable {PK CT Key α : Type} {E : KEM PK CT Key} {W a : ℕ}

namespace State
variable (σ : E.State)

/-- The mean number of queries of key generation that Eve has not recorded. -/
def unknown : ℝ := σ.posterior.ex fun w => #(σ.record.newQueries (E.gen w.1) w.2)

/-- The mean number of them that a run of `Z` finds. -/
def found (Z : Law (QueryAlg E.Point E.Value α)) : ℝ :=
  σ.posterior.ex fun w => ∑ x ∈ σ.record.newQueries (E.gen w.1) w.2, Z.pr (x ∈ ·.asked w.2)

theorem found_add_ex_next_unknown (Z : Law (QueryAlg E.Point E.Value α)) : σ.found Z + (σ.next Z).ex unknown = σ.unknown := by
  rw [show (σ.next Z).ex unknown = _ from σ.ex_next_posterior Z fun _ L w => #(L.newQueries (E.gen w.1) w.2),
    Law.ex_comm, found, ← Law.ex_add]
  refine Law.ex_congr _ fun w => ?_
  simp only [newQueries_add, Law.ex_card_filter, Law.pr_not, ← sum_add_distrib, add_sub_cancel, sum_const, nsmul_one]

/-- To meet a lie, a run in the imaginary world has to find a query of key generation. -/
theorem lieWeight_le_found (Z : Law (QueryAlg E.Point E.Value α)) :
    (σ.lieWeight fun O x => Z.pr (x ∈ ·.asked O)) ≤ σ.found Z := by
  rw [found, σ.ex_posterior]
  refine Law.ex_mono_support _ fun r hr => ?_
  rw [← oracles_bind_imagined (σ.gen_decides r) (σ.pr_yields_pos hr), Law.ex_bind]
  exact Law.ex_mono_support _ fun O hO => Law.ex_mono_support _ fun O' hO' =>
    sum_le_sum_of_subset_of_nonneg (lies_subset (mem_support_oracles.1 hO) hO') fun _ _ _ => Law.pr_nonneg ..

/-- A run that finds nothing cannot tell the true oracle from a fresh one. The forgery is a coupling of the two. -/
theorem fresh_le_add_found (Z : Law (QueryAlg E.Point E.Value Prop)) :
    (Z.ex fun A => σ.record.oracles.pr (A.run ·)) ≤ (Z.ex fun A => σ.posterior.pr (A.run ·.2)) + σ.found Z := by
  have fresh : (Z.ex fun A => σ.record.oracles.pr (A.run ·)) = σ.coins.ex fun _ => σ.record.oracles.ex fun O => Z.pr (·.run O) :=
    (Law.ex_comm ..).trans (Law.ex_const ..).symm
  have real : (Z.ex fun A => σ.posterior.pr (A.run ·.2)) = σ.coins.ex fun r => σ.record.oracles.ex fun O =>
      (imagined (σ.Yields r) (E.gen r) σ.record O).ex fun O' => Z.pr (·.run O') := by
    refine (Law.ex_comm ..).trans ((σ.ex_posterior _).trans (Law.ex_congr_support _ fun r hr => ?_))
    rw [← oracles_bind_imagined (σ.gen_decides r) (σ.pr_yields_pos hr)]
    rfl
  refine le_trans ?_ (add_le_add le_rfl (σ.lieWeight_le_found Z))
  simp only [fresh, real, lieWeight, ← Law.ex_add]
  exact Law.ex_mono _ fun r => Law.ex_mono _ fun O => Law.const_le_ex _ fun O' => (close_of_lies Z O O').symm.pr_le id

/-- A rehearsal begins with a run of Bob. -/
theorem found_encryption_le : σ.found σ.encryption ≤ σ.found σ.rehearsal :=
  Law.ex_mono _ fun w => sum_le_sum fun x _ => σ.forger.const_le_ex fun F => (unif E.BobCoins).pr_mono fun ω asked => by
    simp only [QueryAlg.asked_bind]
    exact List.mem_append_left _ asked

end State

/-- With fewer than `t` rehearsals, Eve comes within `2a / t` of Alice. -/
theorem attack_on_long_keys [Nonempty Key] (hW : E.QueriesAtMost W) (ha : E.GenQueriesAtMost a) (t : ℕ) [NeZero t] :
    E.Breakable (2 * t * W) (E.agreement - 2 * (a / t)) := by
  refine (E.breakable_start _).mono le_rfl ?_
  set D := E.afterRehearsals 0 t
  have value : D.ex (·.value W) ≤ E.start.ex (·.value (2 * t * W)) := (ex_afterRehearsals_value_le hW 0 t).trans
    (Law.ex_le_const _ fun j => Law.ex_mono _ fun σ : E.State => σ.value_mono (Nat.mul_le_mul_right W (by omega)))
  have rare : (D.ex fun σ => σ.found σ.rehearsal) ≤ a / t := by
    refine (ex_stopAtRandom_le_div (Φ := State.unknown) (fun _ => Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _)
      (fun σ => (σ.found_add_ex_next_unknown _).le) t).trans ?_
    gcongr
    exact Law.ex_le_const _ fun σ => Law.ex_le_const _ fun w => Nat.cast_le.2 (card_newQueries_le.trans (ha _ _))
  have decrypts : D.ex State.agreement ≤ D.ex fun σ => σ.value W + 2 * σ.found σ.rehearsal := D.ex_mono fun σ => by
    have lies : σ.lieWeight (E.visits σ.pk) ≤ σ.found σ.encryption := σ.lieWeight_le_found σ.encryption
    linarith [σ.agreement_le_fresh_rehearsal, σ.fresh_le_add_found σ.rehearsal, σ.rehearsal_le_value hW, σ.found_encryption_le]
  rw [Law.ex_add, Law.ex_const_mul, ex_afterRehearsals_agreement] at decrypts
  linarith

end MerkleKeySize.KEM
