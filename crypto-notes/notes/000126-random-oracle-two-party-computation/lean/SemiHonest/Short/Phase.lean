import SemiHonest.Short.Phase.Interference
import SemiHonest.Short.Phase.Drift
import SemiHonest.Short.Phase.Ending
import SemiHonest.Short.Phase.Groups

/-!
# One learning phase

The rest of the proof needs to know five things about a phase.

* `cheap`: Eve asks few queries.
* `ex_against`: her answers may as well be coin tosses.
* `Ready.total_le`: the total weight of the pairs of candidates hardly grows.
* `Ready.potential_ge`: the potential hardly falls, even if all is lost whenever the phase fails.
* `Ready.pr_group_le`: someone who has not seen her work is unlikely to stumble on one of her groups.

The fourth is put together here.
-/

noncomputable section
namespace SemiHonest.Short.Phase
open Classical Finset

variable {Z I S : Type} [Fintype Z] [Fintype I] [Fintype S] {ph : Phase Z I S} {k : ℕ} {γ : ℝ}

theorem Ready.potential_le (h : ph.Ready k γ) {τ : Notes Z} (reached : τ ∈ ph.lazily.support) :
    potential ph.params ph.sender (ph.remaining τ) τ ≤ ph.sender.total τ.table * (2 * ph.scale) := by
  have fines : (ph.pairs τ fun _ _ => -1 * 1) ≤ ph.pairs τ (fine k τ) := ph.pairs_mono fun u v => by
    grw [fine, ← ind_nonneg]; norm_num
  grw [h.potential_eq, ← fines, pairs_const_mul, neg_one_mul, neg_neg, pairs_one, h.remaining_total_le τ reached]

/-- **Little weight is lost in a phase.** Interference costs a fraction `γ / 5` of the weight. The phase fails only if Eve
gives up or exceeds her quota, and both are rare. -/
theorem Ready.potential_ge (h : ph.Ready k γ) (long : 2 * (ph.start.spent + ph.params.quota) < ph.params.steps) :
    potential ph.params ph.sender ph.receiver ph.start -
        γ * (ph.sender.total ph.start.table * ph.receiver.total ph.start.table) ≤
      ph.lazily.ex fun τ => if ph.Succeeds τ then potential ph.params ph.sender (ph.receiver.without τ.banned) τ else 0 := by
  have writeOff : ∀ τ ∈ ph.lazily.support, potential ph.params ph.sender (ph.remaining τ) τ -
      2 * ph.scale * (ph.sender.total τ.table * ind (ph.Drifted τ) + ph.sender.total τ.table * ind (ph.Overspent τ)) ≤
        if ph.Succeeds τ then potential ph.params ph.sender (ph.remaining τ) τ else 0 := fun τ reached => by
    have causes : ind (¬ph.Succeeds τ) ≤ ind (ph.Drifted τ) + ind (ph.Overspent τ) :=
      (ind_mono (by have := h.succeeds long reached; tauto)).trans ind_or_le
    grw [← mul_add, ← causes]
    split_ifs with success
    · simp [success]
    · rw [ind_pos success]; linarith [h.potential_le reached]
  refine le_trans ?_ (Law.ex_mono_support _ writeOff)
  rw [Law.ex_sub, Law.ex_const_mul, Law.ex_add]
  have interference := h.ex_potential_ge
  have drifted := h.drifted_rare
  have slack := mul_nonneg h.γ_pos.le ph.startWeight_nonneg
  rw [startWeight] at interference drifted slack
  grw [← scale, h.overspent_rare]
  linarith

end SemiHonest.Short.Phase
