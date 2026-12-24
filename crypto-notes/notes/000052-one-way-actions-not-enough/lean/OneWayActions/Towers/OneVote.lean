import OneWayActions.Towers.ShortLists

/-!
# The sample predicts one vote

This is Lemma 5.2 for any two hashes that are nested as in a tower. The sample gets the shares of the few serious candidates
nearly right and elects nobody else. It cannot call a close vote, but a random threshold makes close votes rare.
-/

noncomputable section
namespace OneWayActions.RandomHash
open Classical

variable {Ω : Type} {coarse fine : RandomHash Ω} {sample : fine.Key → Law coarse.Key} {θ ε δ η p L : ℝ}

/-- **Lemma 5.2(c).** Let the list `Λ` account for all who reach the threshold `t`, in the sample or in the whole vote. If
the sample is accurate on the list and the vote is not close, then the same classes win in both. -/
theorem Refines.same_winners (refines : coarse.Refines fine sample) {Φ : coarse.Voter} {ω' : fine.Key} {Λ : Finset Ω} {t : ℝ}
    (listed : ∀ u, t ≤ coarse.share Φ (sample ω') u → fine.Meets ω' u Λ)
    (popular : ∀ z, t ≤ coarse.share Φ coarse.keys z → z ∈ Λ)
    (accurate : ∀ z ∈ Λ, |coarse.share Φ (sample ω') z - coarse.share Φ coarse.keys z| ≤ η)
    (notClose : ∀ z, η < |coarse.share Φ coarse.keys z - t|) :
    fine.hash ω' '' {u | t ≤ coarse.share Φ (sample ω') u} = fine.hash ω' '' {z | t ≤ coarse.share Φ coarse.keys z} := by
  have agree (z : Ω) (mem : z ∈ Λ) : t ≤ coarse.share Φ (sample ω') z ↔ t ≤ coarse.share Φ coarse.keys z := by
    obtain ⟨low, high⟩ := abs_le.1 (accurate z mem)
    rcases lt_abs.1 (notClose z) with far | far <;> constructor <;> intro <;> linarith
  ext v
  constructor
  · rintro ⟨u, wins, rfl⟩
    obtain ⟨z, mem, same⟩ := listed u wins
    exact ⟨z, (agree z mem).1 (le_of_le_of_eq wins (refines.share_eq Φ same).symm), same⟩
  · rintro ⟨z, wins, rfl⟩
    exact ⟨z, (agree z (popular z wins)).2 wins, rfl⟩

/-- **Lemma 5.2.** Let the threshold be at least `θ`, and within `η` of any given number with probability at most `p`. Then
the sample names the classes of the winners, unless it has an unlisted winner, is inaccurate, or meets a close vote. -/
theorem HasShortLists.pr_mispredicted_le (lists : coarse.HasShortLists fine sample θ L ε)
    (refines : coarse.Refines fine sample) (fair : IsFair coarse.keys fine.keys sample δ)
    (separates : coarse.Separates ((θ / 2) ^ 2 / 2)) (Φ : coarse.Voter) (threshold : Law ℝ) (pos : 0 < η)
    (narrow : η ≤ θ / 2) (high : ∀ t ∈ threshold.support, θ ≤ t) (spread : ∀ x, (threshold.pr fun t => |x - t| ≤ η) ≤ p) :
    (threshold.ex fun t => fine.keys.pr fun ω' =>
      fine.hash ω' '' {u | t ≤ coarse.share Φ (sample ω') u} ≠ fine.hash ω' '' {z | t ≤ coarse.share Φ coarse.keys z}) ≤
    ε + (L + 2 / (θ / 2)) * δ / η ^ 2 + 2 / (θ / 2) * p := by
  obtain ⟨Λ, short, unlisted⟩ := lists Φ
  obtain ⟨serious, few, popular⟩ := separates.exists_popular (pos.trans_le narrow) Φ
  have both : ((Λ ∪ serious).card : ℝ) ≤ L + 2 / (θ / 2) :=
    le_trans (by exact_mod_cast Finset.card_union_le Λ serious) (add_le_add short few)
  have badSample := (Law.pr_or_le _ _ _).trans (add_le_add unlisted (pr_share_inaccurate_le fair Φ both pos))
  have close : (threshold.pr fun t => ∃ z ∈ serious, |coarse.share Φ coarse.keys z - t| ≤ η) ≤ 2 / (θ / 2) * p :=
    (threshold.pr_exists_mem_le_card_mul serious fun z _ => spread _).trans
      (mul_le_mul_of_nonneg_right few ((Law.pr_nonneg _ _).trans (spread 0)))
  -- If the sample is good and the vote is not close, then `same_winners` applies to the two lists together.
  refine le_trans ?_ (add_le_add badSample close)
  rw [threshold.pr_eq, ← threshold.ex_const (fine.keys.pr _), ← Law.ex_add]
  refine threshold.ex_mono_support fun t mem => ?_
  have atLeast := high t mem
  split_ifs with isClose
  · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
  rw [add_zero]
  refine Law.pr_mono _ fun ω' wrong => ?_
  by_contra good
  push Not at good isClose
  refine wrong (refines.same_winners (fun u wins => ?_) (fun z wins => ?_) good.2 fun z => ?_)
  · exact (good.1 u (atLeast.trans wins)).imp fun z => And.imp_left (Finset.mem_union_left _)
  · exact Finset.mem_union_right _ (popular z (by linarith))
  · rcases le_or_gt (θ / 2) (coarse.share Φ coarse.keys z) with large | small
    · exact isClose z (popular z large)
    · exact lt_abs.2 (.inr (by linarith))

end OneWayActions.RandomHash
