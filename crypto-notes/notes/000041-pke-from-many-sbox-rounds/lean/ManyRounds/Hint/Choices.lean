import ManyRounds.Hint.Fresh
import ManyRounds.Hint.Hiding
import ManyRounds.Hint.Plenty
import ManyRounds.Hint.References
import ManyRounds.Hint.Served

/-! # The cipher provides a dialogue that works

Nothing in this file assumes that the cipher is secure. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ} {C : Design D u}

private theorem pr_key_pools (L : Lists C R) (E : C.Key R → (∀ j : Fin R, L.Pools j) → Prop) :
    (unif L.Outcome).pr (fun ω => E ω.key ω.pools) = (unif (C.Key R)).ex fun key => (unif _).pr (E key) := by
  refine (pr_law (Lists.Outcome.equiv L) fun p => E p.1 p.2.1).symm.trans ?_
  rw [law_bijective (Lists.Outcome.equiv L).bijective, pr_unif_prod]
  exact congrArg _ (funext fun key => pr_unif_fst (E key))

private theorem pr_key (L : Lists C R) (E : C.Key R → Prop) : (unif L.Outcome).pr (fun ω => E ω.key) = (unif _).pr E :=
  (pr_key_pools L fun key _ => E key).trans (congrArg _ (funext fun _ => Law.ex_const _ _))

/-- With suitable lists and positions, almost every outcome is good, and the seeds of the answers no are hidden. -/
theorem exists_dialogue (large : Large R D u) (C : Design D u) : ∃ (L : Lists C R) (P : ∀ j : Fin R, L.Placement j),
    (unif L.Outcome).pr (fun ω => ¬Lists.Good P ω) ≤ 18 / seedLength R D u ∧
      (Lists.dialogue P).Hides (18 / seedLength R D u) := by
  obtain ⟨kept, probes, fewKept, fewProbes, plenty⟩ := exists_kept_and_probes large C
  obtain ⟨references, fewReferences, zero, fingerprints⟩ := exists_references large C
  let L : Lists C R := ⟨kept, probes, references, fewKept, fewProbes, fewReferences, zero⟩
  obtain ⟨P, fresh⟩ := Lists.exists_placement large L
  have served : (unif L.Outcome).pr (fun ω => (Plentiful kept ω.key ∧ OftenCovered kept probes ω.key) ∧
      ∃ j, ¬(P j).Served ω.key (ω.pools j)) ≤ 1 / seedLength R D u := by
    rw [pr_key_pools L fun key pools =>
      (Plentiful kept key ∧ OftenCovered kept probes key) ∧ ∃ j, ¬(P j).Served key (pools j)]
    refine Law.ex_le_const _ fun key => ?_
    by_cases h : Plentiful kept key ∧ OftenCovered kept probes key
    · exact (Law.pr_mono _ fun _ => And.right).trans (Lists.pools_serve large P h.1 h.2)
    · simp only [h, false_and, Law.pr, ite_false, Law.ex_const]
      positivity
  rw [← pr_key L] at plenty fingerprints
  have good : (unif L.Outcome).pr (fun ω => ¬Lists.Good P ω) ≤ 4 / seedLength R D u := by
    refine le_trans (Law.pr_mono _ fun ω bad => ?_) (((Law.pr_or_le _ _ _).trans (add_le_add plenty
      ((Law.pr_or_le _ _ _).trans (add_le_add fingerprints served)))).trans (le_of_eq (by ring)))
    by_contra fine
    simp only [not_or, not_not] at fine
    exact bad ⟨fine.1.1, fine.2.1, fun j => not_not.1 fun unserved => fine.2.2 ⟨fine.1, j, unserved⟩⟩
  refine ⟨L, P, good.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)), ?_⟩
  rw [show (18 / seedLength R D u : ℝ) = 3 * (6 / seedLength R D u) by ring]
  refine Lists.dialogue_hides large P (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (le_trans (Law.pr_mono _ ?_) (((Law.pr_or_le _ _ _).trans (add_le_add fresh good)).trans (le_of_eq (by ring))))
  exact fun ω ⟨j, stale⟩ => (Classical.em (Lists.Good P ω)).imp_left fun h => ⟨j, h.served j, stale⟩

end ManyRounds
