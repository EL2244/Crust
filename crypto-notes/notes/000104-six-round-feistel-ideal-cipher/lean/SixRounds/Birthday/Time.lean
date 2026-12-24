import SixRounds.Birthday.Time.Steps
import SixRounds.Birthday.Instances

/-!
# The running time for the two constructions on bit strings

The operations of both networks are a few XORs, so `Network.Computed.runsInPolyTime` applies to them.
-/

noncomputable section
namespace SixRounds.Birthday
open Cryptography Complexity

variable {m : Params → ℕ}

theorem feistel_runsInPolyTime (hm : PTime enc m) :
    RunsInPolyTime fun p : Params => (feistelNetwork (Str p.κ) (Str p.n)).simulator (m p) := by
  refine Network.Computed.runsInPolyTime ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by ptime) hm
  all_goals
    try simp only [feistelNetwork, nextLevel, nextRound, sub_eq_add_neg, ZModModule.neg_eq_self]
    ptime

theorem evenMansour_runsInPolyTime (hm : PTime enc m) : RunsInPolyTime fun p : Params =>
    (evenMansourNetwork (fun _ (k : Str p.n) => k) (fun _ k => k) fun _ _ _ _ => rfl).simulator (m p) := by
  refine Network.Computed.runsInPolyTime ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by ptime) hm
  all_goals
    try simp only [evenMansourNetwork, finalKey, nextLevel, nextRound, sub_eq_add_neg, ZModModule.neg_eq_self]
    ptime

end SixRounds.Birthday
