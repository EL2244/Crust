import CostOfPrivacy.Statements
import Shared.Probability.Basic

/-!
# Every function has a perfect PSM protocol

The common randomness shifts the truth table in every coordinate and covers each entry with one mask for each party.
Party `i` sends the masked table, its shifted input, and its masks for the entries that agree with that input. The
referee gets all the masks of just one entry, the one that holds the output.
-/

noncomputable section

namespace CostOfPrivacy

namespace OneTimeTable

open Finset

variable {k n : ℕ} (f : Fn k n)

/-- The shifts, and the masks of each party. -/
abbrev Pad (k n : ℕ) := Inputs k n × (Fin k → Fn k n)

def message (i : Fin k) (y : Str n) (r : Pad k n) : Str n × Fn k n × Fn k n :=
  (y + r.1 i, fun z => if z i = y + r.1 i then r.2 i z else 0, fun z => f (z - r.1) + ∑ j, r.2 j z)

/-- The referee takes the masked table from the party `first`. -/
def protocol (first : Fin k) : PSM k n where
  Msg _ := Str n × Fn k n × Fn k n
  Rand := Pad k n
  rand := unif (Pad k n)
  enc := message f
  dec m := (m first).2.2 (fun i => (m i).1) - ∑ j, (m j).2.1 fun i => (m i).1

theorem correct (first : Fin k) (x : Inputs k n) (r : Pad k n) :
    (protocol f first).dec (fun i => message f i (x i) r) = f x := by
  simp only [protocol, message, ite_true, add_sub_cancel_right]
  exact congrArg f (add_sub_cancel_right x r.1)

theorem messages_eq (first : Fin k) {x x' : Inputs k n} (same : f x = f x') :
    (protocol f first).messages x = (protocol f first).messages x' := by
  -- Change the shifts so that `x'` lands where `x` did. Each entry that this changes has a mask that is not sent.
  have hidden (s z : Inputs k n) : ∃ fix : Fin k → Bit, (∀ i, z i = x i + s i → fix i = 0) ∧
      ∑ i, fix i = f (z - s) - f (z - (s + (x - x'))) := by
    by_cases h : z = x + s
    · exact ⟨0, fun _ _ => rfl, by simp [h, same, show x + s - (s + (x - x')) = x' by abel]⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      exact ⟨fun i => if i = j then f (z - s) - f (z - (s + (x - x'))) else 0,
        fun i hi => ite_eq_right fun (e : i = j) => hj (e ▸ hi), by simp⟩
  choose fix unsent total using hidden
  let change (r : Pad k n) : Pad k n := (r.1 + (x - x'), r.2 + fun i z => fix r.1 z i)
  have bijective : Function.Bijective change := Finite.injective_iff_bijective.1 fun ⟨s, ρ⟩ ⟨s', ρ'⟩ h => by
    obtain rfl : s = s' := add_right_cancel (Prod.mk.inj h).1
    exact Prod.ext rfl (add_right_cancel (Prod.mk.inj h).2)
  show law (fun r i => message f i (x i) r) = law fun r i => message f i (x' i) r
  rw [← law_comp (law_bijective bijective) fun r i => message f i (x' i) r]
  refine law_congr fun r => funext fun i => ?_
  have lands : x' i + (change r).1 i = x i + r.1 i := by simp only [change, Pi.add_apply, Pi.sub_apply]; abel
  rw [message, message, lands]
  refine Prod.ext rfl (Prod.ext (funext fun z => ?_) (funext fun z => ?_))
  · by_cases h : z i = x i + r.1 i <;> simp [change, h, unsent]
  · simp only [change, Pi.add_apply, sum_add_distrib, total]; ring

end OneTimeTable

open OneTimeTable in
theorem simultaneous_messages_suffice : SimultaneousMessagesSuffice := by
  intro k n f hk
  refine ⟨protocol f ⟨0, hk⟩, fun x => ((unif (Pad k n)).pr_eq_zero fun r h => h (correct f _ x r)).le,
    fun b => (protocol f ⟨0, hk⟩).messages (Function.invFun f b), fun x => ?_⟩
  exact (statDist_eq_zero_iff.2 (messages_eq f _ (Function.invFun_eq ⟨x, rfl⟩).symm)).le

end CostOfPrivacy
