import Counters.CleanRuns
import Counters.UpToCollision
/-! # In the recursive model a deposit lands and its rest is spent, against a random oracle -/
namespace PrivacyGame.Recursive.Run
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
local notation "P" => ToySizeRuns.P
def deposit : Side G := side 0 [.opn 5 5] (-10) 77
def spend : Side G := side 0 [.inp (.rest 1)]
def unsent : Ans G → Bool | .sent .. => false | _ => true
/-- A if l = [(1, 1)], else the output true -/
def landed (l : List (Nat × Nat)) (A : Adv G) : Adv G := l.casesOn (motive := fun _ => Adv G) (.out true) fun x t =>
  t.casesOn (motive := fun _ => Adv G) (if x.1 = 1 ∧ x.2 = 1 then A else .out true) fun _ _ => .out true
/-- a deposit is mined; then the payer spends its rest | pays p. The output is false iff all is answered. -/
def probe (p : Side G) : Adv G :=
  .query (.unseen true (.addr 0)) fun _ => .query (pay 1 deposit deposit 0 1 (bij [])) fun
    | .sent _ (some (.inl Y)) .. => .query (.block [Y]) fun
      | .joined l => landed l (.call (.ask (.pub, [])) fun _ => .query (pay 2 spend p 1 0 (bij [])) fun a => .out (unsent a))
      | _ => .out true
    | _ => .out true
theorem probe_sure : Sure (playT P ToySizeRuns.S R false false (probe spend)) [] := by ksure
theorem probe_small0 (t) : Small (playT P ToySizeRuns.S R false t (probe spend)) 99999 := by ksmall
theorem probe_small1 (t) : Small (playT P ToySizeRuns.S R true t (probe spend)) 99999 := by ksmall
/-- under all the clauses, the deposit lands and a payment that spends its rest is answered, but for a chance below 2^-218 -/
theorem probe_served : ∃ l₀, ∀ l, l₀ ⊆ l → Ex (2 ^ 256) l (fun ω =>
    if play (P).E (P).M sch (X P R) ω false (probe spend) then 1 else 0) ≤ 1 / 2 ^ 218 := by
  have hN : 0 < 2 ^ 256 := by decide
  obtain ⟨l₀, g⟩ := between (Q := 100000) (Z := fun _ => 100000) hN (playT P ToySizeRuns.S R · · (probe spend))
    (play (P).E (P).M sch (X P R) · · (probe spend)) (fun _ _ _ => real_play ToySizeRuns.P_ok ToySizeRuns.S_ok (by decide) _)
    (fun _ _ => one_weight ToySizeRuns.P_ok _) fun s t =>
      have := small_bounded (N := 2 ^ 256) _ _ (show Small (playT P ToySizeRuns.S R s t (probe spend)) 99999 by
        cases s; exacts [probe_small0 t, probe_small1 t])
      upto_of _ _ this.1 this.2
  obtain ⟨l₁, h⟩ := probe_sure.seldom hN (probe_small0 false)
  refine ⟨l₀ ++ l₁, fun l hl => ?_⟩
  obtain ⟨e, lo, up, two⟩ := g l fun _ m => hl (List.mem_append_left _ m)
  have := h l fun _ m => hl (List.mem_append_right _ m)
  rw [← e] at this
  have := up false; have := up true; have := lo true; have := two false; have := two true
  simp only [Bool.not_true, Bool.not_false] at *
  norm_num at *; linarith
#print axioms probe_served
end PrivacyGame.Recursive.Run
