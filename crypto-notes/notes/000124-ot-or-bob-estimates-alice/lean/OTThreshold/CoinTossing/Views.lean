import OTThreshold.Background.Executions
import OTThreshold.Background.Predictors
import OTThreshold.CoinTossing.Gain
import OTThreshold.Definitions.Tasks

/-! # A coin toss, stopped early

The parties are numbered `0` and `1`, as in `FailStop`. What a party has seen after `k` messages, and what it would output
then, are read off its final view in an honest execution. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

theorem View.upTo_upTo (v : View Unit) {j k : ℕ} (le : j ≤ k) : (v.upTo k).upTo j = v.upTo j := by
  simp [View.upTo, List.take_take, le]

@[ptime] theorem View.ptime_upTo {α : Type} {e : α → Tree} {v : α → View Unit} {k : α → ℕ} (hv : PTime e v)
    (hk : PTime e k) : PTime e fun a => (v a).upTo (k a) := by
  unfold View.upTo
  ptime

namespace Coins

/-- Of a pair of things, one Alice's and one Bob's, the one that belongs to the party `p`. -/
def own {α : Type} (p : Fin 2) (v : α × α) : α := if p = 0 then v.1 else v.2

/-- The backup bit: the other party's output if `p` quits after `k` messages. -/
def backup (π : Protocol F2 F2) (p : Fin 2) (k : ℕ) (v : View Unit × View Unit) : F2 :=
  if p = 0 then π.outB (v.2.upTo k) else π.outA (v.1.upTo k)

/-- The view that `p` will have once it has sent its next message. -/
def next (π : Protocol F2 F2) (p : Fin 2) (w : View Unit) : View Unit :=
  ⟨(), w.tape, w.messages ++ [if p = 0 then π.sayA w else π.sayB w]⟩

/-- The mean of the sign is twice the bias. -/
theorem abs_ex_bitSign (μ : Law F2) : |μ.ex bitSign| = 2 * |μ.pr (· = 1) - 1 / 2| := by
  rw [μ.ex_bitSign fun b => b, abs_sub_comm, ← abs_two (α := ℝ), ← abs_mul, abs_two, mul_sub]
  norm_num

theorem ex_outcome (A : FailStop) (κ : ℕ) (π : Protocol F2 F2) (φ : F2 → ℝ) :
    (A.outcome κ π).ex φ = (π.views () ()).ex fun v => (randomTape (A.coins κ)).ex fun r => φ <| backup π A.party
      ((List.range π.rounds).findIdx fun k => k % 2 = A.party.val && A.quits κ (r, (own A.party v).upTo k)) v :=
  Law.ex_comm (randomTape (A.coins κ)) (π.views () ()) _

/-- `2` if the honest outputs differ, and `0` if not. -/
def differ (π : Protocol F2 F2) (v : View Unit × View Unit) : ℝ := |bitSign (π.outB v.2) - bitSign (π.outA v.1)|

/-- An efficient protocol of `R` messages in which honest parties output the same uniform bit, up to a negligible error. -/
structure IsCoinToss (π : ℕ → Protocol F2 F2) (R : ℕ) : Prop where
  ppt : IsPPT π
  rounds : ∀ κ, (π κ).rounds = R
  correct : Negligible fun κ => statDist (π κ).source.outputs (law fun c : F2 => (c, c))

namespace IsCoinToss
variable {π : ℕ → Protocol F2 F2} {R κ k : ℕ} {v : View Unit × View Unit} (toss : IsCoinToss π R)
include toss

theorem efficient_next (p : Fin 2) : Efficient fun κ => next (π κ) p := by
  unfold next
  efficient [toss.ppt.sayA.call, toss.ppt.sayB.call]

theorem exists_tapes (hv : v ∈ ((π κ).views () ()).support) :
    ∃ r s, v = (⟨(), r, (π κ).history () () r s R⟩, ⟨(), s, (π κ).history () () r s R⟩) := by
  obtain ⟨⟨r, s⟩, -, rfl⟩ := Law.mem_support_map.1 hv
  exact ⟨r, s, by simp [toss.rounds]⟩

theorem length_upTo (hv : v ∈ ((π κ).views () ()).support) (p : Fin 2) (le : k ≤ R) :
    ((own p v).upTo k).messages.length = k := by
  obtain ⟨r, s, rfl⟩ := toss.exists_tapes hv
  by_cases alice : p = 0 <;> simp [own, View.upTo, alice, le]

theorem next_upTo (hv : v ∈ ((π κ).views () ()).support) (lt : k < R) :
    next (π κ) (sender k) ((own (sender k) v).upTo k) = (own (sender k) v).upTo (k + 1) := by
  obtain ⟨r, s, rfl⟩ := toss.exists_tapes hv
  by_cases even : k % 2 = 0 <;>
    simp [next, own, sender, View.upTo, even, ProtocolWithInputs.take_history, lt.le, Nat.succ_le_of_lt lt,
      ProtocolWithInputs.history_succ]

theorem upTo_last (hv : v ∈ ((π κ).views () ()).support) : v.1.upTo R = v.1 ∧ v.2.upTo R = v.2 := by
  obtain ⟨r, s, rfl⟩ := toss.exists_tapes hv
  simp [View.upTo, ProtocolWithInputs.take_history]

/-- A party that never quits leaves the other with its honest output. -/
theorem backup_last (hv : v ∈ ((π κ).views () ()).support) (p : Fin 2) :
    backup (π κ) p R v = if p = 0 then (π κ).outB v.2 else (π κ).outA v.1 := by
  rw [backup, (toss.upTo_last hv).1, (toss.upTo_last hv).2]

/-- For large `κ`, Alice's output is nearly uniform, and Bob's is nearly always the same. -/
theorem nearly_correct {η : ℝ} (hη : 0 < η) : ∀ᶠ κ in Filter.atTop,
    |((π κ).views () ()).ex fun v => bitSign ((π κ).outA v.1)| ≤ η ∧ ((π κ).views () ()).ex (differ (π κ)) ≤ η := by
  filter_upwards [(toss.correct 0).eventually_le_const (half_pos hη)] with κ small
  rw [pow_zero, one_mul] at small
  have close := (close_statDist _ _).mono small
  have mean := close.abs_ex_sub_le_mul (φ := fun c => bitSign c.1) (l := -1) (u := 1)
    (fun _ => (abs_le.1 (abs_bitSign _).le).1) fun _ => (abs_le.1 (abs_bitSign _).le).2
  have apart := close.abs_ex_sub_le_mul (φ := fun c => |bitSign c.2 - bitSign c.1|) (l := 0) (u := 2)
    (fun _ => abs_nonneg _) fun _ => (abs_sub _ _).trans (by norm_num)
  simp only [ex_law, ex_unif_F2, bitSign_zero, bitSign_one, sub_self, abs_zero, add_neg_cancel, add_zero, zero_div,
    sub_zero] at mean apart
  exact ⟨mean.trans_eq (by ring), (le_abs_self _).trans (apart.trans_eq (by ring))⟩

/-- The views after `k` messages are those of a protocol. -/
theorem views_stopped (le : k ≤ R) (κ : ℕ) :
    { π κ with rounds := k }.views () () = ((π κ).views () ()).map fun v => (v.1.upTo k, v.2.upTo k) := by
  simp [ProtocolWithInputs.views, (π κ).history_congr { π κ with rounds := k } rfl rfl, View.upTo, toss.rounds,
    ProtocolWithInputs.take_history, le]

end IsCoinToss
end Coins
end OTThreshold
