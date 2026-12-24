import PrunedLedger.PairedGame
import PrunedLedger.PairedPlan
import PrunedLedger.PairedRelease
import PrunedLedger.LeakVerdicts
import Ledger.IdealToBound
namespace PrunedLedger
open Hide
variable {P : Rows} {S : Setup} {U N Q Z0 Z1 : Nat}
theorem steps (hP : P.Ok) {ω} (rs) : ∀ m : Pair U, Step P S rs ω N m
  | .address x => step_address hP x | .opn p i fee => step_opn hP p i fee | .list x f => step_list hP x f
  | .credit x => step_credit hP x | .plan x => step_plan hP x | .release p ch ℓ fee => step_release hP p ch ℓ fee
theorem pr_real (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : Adv U) (s) (hs : (real (play P S A)).supp N ⊆ s) :
    pr N true (real (play P S A)) (fun _ => none) =
      Ex N s fun ω => if gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], [], []⟩ then 1 else 0 := by
  rw [pr_eager hN true _ (real_run (fun _ => 0) _).2 _ s (by simp) fun c hc _ => hs hc]
  simp only [Option.getD_none, (real_run _ _).1, play_eq hP hS]; rfl
theorem paired_game (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : Adv2 U)
    (b0 : Bounded N Q Z0 (ideal (play P S (A.side P false)) .init) fun _ => none)
    (c0 : Counted N Q (ideal (play P S (A.side P false)) .init) fun _ => none)
    (b1 : Bounded N Q Z1 (ideal (play P S (A.side P true)) .init) fun _ => none)
    (c1 : Counted N Q (ideal (play P S (A.side P true)) .init) fun _ => none) : ∃ s₀, ∀ s, s₀ ⊆ s →
    |Ex N s (fun ω => if gameR P S (envR S ω) (A.side P false) ⟨[], [], []⟩ ⟨[], [], []⟩ then 1 else 0)
      - Ex N s (fun ω => if gameR P S (envR S ω) (A.side P true) ⟨[], [], []⟩ ⟨[], [], []⟩ then 1 else 0)|
      ≤ 2 * Q * (Z0 + Z1) / N := by
  refine ⟨(real (play P S (A.side P false))).supp N ++ (real (play P S (A.side P true))).supp N, fun s hs => ?_⟩
  rw [← pr_real hP hS hN _ s (fun _ h => hs (List.mem_append_left _ h)), ← pr_real hP hS hN _ s (fun _ h => hs (List.mem_append_right _ h))]
  have h0 := two_sides hN _ _ b0 c0 b1 c1 fun ω _ =>
    let ⟨t, w, h⟩ := one_tree (ω := ω) (N := N) hP (steps hP) A
    ⟨_, _, fun n F => ⟨h false true n F, h true false n F⟩, t.sides hN w⟩
  have h1 := two_sides hN _ _ b1 c1 b0 c0 fun ω _ =>
    let ⟨t, w, h⟩ := one_tree (ω := ω) (N := N) hP (steps hP) A
    ⟨_, _, fun n F => ⟨h true true n F, h false false n F⟩, by
      rw [← t.sides_eq true w, t.sides_eq false w]; exact t.sides hN w⟩
  rw [add_comm] at h1
  rw [abs_le]; constructor <;> linarith
end PrunedLedger
