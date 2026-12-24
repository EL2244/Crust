import Game.LoggedRuns
/-! Planted faults, on the toy hash. With each fault a play tells the side under all the clauses; without it the play gives one output on both sides. -/
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
namespace PrivacyGame
open Recursive.Run (ω bij)
/-- nullifiers that ignore the epoch -/
def undated : K Tag Nat → Nat | .call .nf [m, _] => ω (.call .nf [m, 0]) | c => ω c
/-- the coins that f picks are all 1 -/
def flat (f : List Nat → Bool) : K Tag Nat → Nat | .call .co a => if f a then 1 else ω (.call .co a) | c => ω c
namespace Logged.Run
open Recursive.Run (the)
def plants : List ((K Tag Nat → Nat) × Scr Unit) := [
  (undated, start fun _ => do
    wait 3; let Y ← sent (pay 2 one one 4 1 (bij [])); wait 4
    want (shared (← sent (pay 3 one (side 0 [n 1]) 8 1 (bij []))).1 Y.1 ≠ 0)),
  (flat (·[1]? = some 0), start fun _ => do                                       -- inputs keep their order
    let Y ← sent (pay 2 one one 1 1 (bij []))
    let Z ← sent (pay 3 (side 0 [n 0, n 1]) (side 0 [n 1, n 0]) 1 1 (bij [(3, [1, 0])])); want (Z.1.nfs.head? = Y.1.nfs.head?)),
  (flat (·[1]? = some 1), start fun a => do                                       -- outputs keep their order
    wait 3
    let Y ← sent (pay 2 (side 0 [n 0, .opn a 1, .sealed (.inl a) 2]) (side 0 [n 0, .sealed (.inl a) 2, .opn a 1]) 1 1 (bij [(2, [0, 2, 1])]))
    let x ← got' (the Y.2)
    want (Y.1.cms.head? = some (← call (.ask (.cm, [← call (.ask (.own, [x.2.2.rcm, a])), x.2.2.ψ, 1]))))),
  (flat (·[1]? = some 3), do                                                      -- commitments without randomness
    let a ← addr 0 0
    let Y ← sent (pay 1 (side 0 [.sealed (.inl a) 1] (-5)) (side 0 [.sealed (.inl a) 2] (-5)) 0 1 (bij []))
    want (Y.1.cms = [← call (.ask (.cm, [← call (.ask (.own, [1, a])), ← call (.ask (.pad, 1 :: Y.1.bs)), 1]))]))]
theorem planted : ∀ w ∈ plants, ∀ b, play 2 P.M (scheme P) (Xs P five 2) w.1 b w.2.adv = !b ∧ run P five w.2 b = run P five w.2 (!b) := by
  decide +kernel
end Logged.Run
namespace Recursive.Run
def plants : List ((K Tag Nat → Nat) × Scr Unit) := [
  (undated, start fun _ => do
    let Y ← sent (pay 2 (side 0 [n 0]) (side 0 [n 0]) 1 0 (bij [])); wait 3
    want ((← sent (pay 3 (side 0 [n 0]) (side 0 [n 1]) 4 0 (bij []))).1.pairs = Y.1.pairs)),
  (flat (·.getLast?.any (· % 8 = 0)), start fun _ => do                           -- actions keep their order
    wait 1
    let Y ← sent (pay 2 (side 0 [n 0]) (side 0 [n 0]) 1 0 (bij []))
    let Z ← sent (pay 3 (side 0 [n 0, n 1]) (side 0 [n 1, n 0]) 1 0 (bij [(3, [1, 0])])); want (Z.1.pairs.head? = Y.1.pairs.head?)),
  (flat (·.getLast?.any (· % 8 = 3)), do                                          -- commitments without randomness
    let a ← addr 0 0
    let Y ← sent (pay 1 (side 0 [.sealed (.inl a) 1] (-5) 77) (side 0 [.sealed (.inl a) 2] (-5) 77) 0 1 (bij []))
    let p := Y.1.pairs.headD (0, 0)
    want (p.1 = (← call (.ask (.cm, [(← call (.ask (.own, [1, a]))).1, p.2, 1]))).1))]
theorem planted : ∀ w ∈ plants, ∀ b, play ToySizeRuns.P.E ToySizeRuns.P.M sch (X ToySizeRuns.P R) w.1 b w.2.adv = !b ∧
    run sch (X ToySizeRuns.P R) w.2 b = run sch (X ToySizeRuns.P R) w.2 (!b) := by decide +kernel
end Recursive.Run
#print axioms Logged.Run.planted
#print axioms Recursive.Run.planted
end PrivacyGame
