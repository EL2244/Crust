import PrunedLedger.PairedGame
import PrunedLedger.PairedPlan
import PrunedLedger.PairedRelease
import PrunedLedger.LeakVerdicts
import Ledger.IdealToBound
namespace PrunedLedger
open Hide
variable {P : Params} {S : Scheme Nat} {U N Q Z0 Z1 : Nat}
theorem steps (hP : P.Ok) {ω} (rs) : ∀ m : Pair U, Step P S rs ω N m
  | .address x => step_address hP x | .opn p i fee => step_opn hP p i fee | .list x f => step_list hP x f
  | .credit x => step_credit hP x | .plan x => step_plan hP x | .release p ch ℓ fee => step_release hP p ch ℓ fee
theorem pr_real (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : Adv U) (s) (hs : (real (play P S A)).supp N ⊆ s) :
    pr N true (real (play P S A)) (fun _ => none) =
      Ex N s fun ω => if gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], []⟩ then 1 else 0 := by
  rw [pr_eager hN true _ (real_run (fun _ => 0) _).2 _ s (by simp) fun c hc _ => hs hc]
  simp only [Option.getD_none, (real_run _ _).1, play_eq hP hS]; rfl
end PrunedLedger
